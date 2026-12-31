/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Eisenstein
public import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Component
public import TauCeti.RingTheory.AdjoinRoot.Pi

import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Polynomial
import TauCeti.RingTheory.AdjoinRoot.QuotientSpan

/-!
# The Rapoport–Zink moduli problem of a division algebra

Let `F` be a finite extension of a nonarchimedean local field `F₀`, and let `D` be the maximal order
of the division algebra of invariant `1 / n` over `F`. Rapoport and Zink define, over the ring of
integers `R` of a large enough extension of `F₀`, a moduli problem of quotients of `D` as a module
over the ring of integers `Z` of `F₀`, by a determinant condition and the Eisenstein conditions.
This file states the moduli problem and proves that it is represented by the base change along
`φ₀ : B → R` of the Drinfeld local model of `D` over the ring of integers `B` of `F`.

## The setting

Only the following properties of the rings are used. The ring `B` is `W[X] ⧸ (Q)` for a `Z`-algebra
`W`, and `ϖ` is the class of `X`; in the case above `W` is the ring of integers of the maximal
unramified subextension of `F / F₀`, `ϖ` is a uniformizer of `F` and `Q` is its minimal polynomial.
A finite family of maps `ψ i : W → R` induces an isomorphism `R ⊗[Z] W ≃ (ι → R)`. This holds for
the embeddings of `W` if `W / Z` is a finite étale Galois extension and `R` is a `W`-algebra
(`TauCeti.Algebra.IsFiniteEtaleTorsor.bijective_productLeftAlgHom_pi`). The structure map
`φ₀ : B → R` restricts to `ψ i₀` on `W`. The algebra `D` over `B` has a presentation
`Π c = σ(c) Π`, `Π ^ n = π`, `D = B' ⊕ B' Π ⊕ ⋯ ⊕ B' Π ^ (n - 1)`
(`TauCeti.CyclicAlgebraPresentation`), where `B'` has rank `n` over `B`.

The rank function of Rapoport and Zink enters through monic polynomials `a i` over `R`: in their
notation `a i` is the product of the linear factors `X - φ(ϖ)` over the embeddings `φ` of `F` which
extend `ψ i` and at which the rank function has the value `n`. Its value at `φ₀` is `1`, and it is
`0` at the remaining embeddings. What is used is that `a i` divides `ψ i (Q)` for `i ≠ i₀`, and that
`a i₀ * (X - φ₀(ϖ))` divides `ψ i₀ (Q)`.

## The moduli problem

Over an `R`-algebra `A` a point (`TauCeti.AlgebraicGeometry.IsRapoportZinkPoint`) is a submodule `N`
of `A ⊗[Z] D` stable under left multiplication by `D`, whose quotient `L` is finite projective of
rank `n + n ^ 2 * ∑ᶠ i, deg (a i)`, such that the elements of `B'` have a prescribed determinant
polynomial on `L`, and such that, for the submodules `L i` of `L` on which `W` acts through `ψ i`,

* `a i (ϖ)` is zero on `L i` for `i ≠ i₀`;
* `(a i₀ * (X - φ₀(ϖ))) (ϖ)` is zero on `L i₀`;
* `⋀ ^ (n + 1) (a i₀ (ϖ))` is zero on `L i₀`.

These are the Eisenstein conditions of Rapoport and Zink. Their rank condition is replaced by the
determinant condition; the equivalence of the two is not proved here.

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

* `TauCeti.AlgebraicGeometry.IsRapoportZinkPoint`: the moduli problem.
* `TauCeti.AlgebraicGeometry.rapoportZinkDetPoly`: the determinant polynomial in it.
* `TauCeti.AlgebraicGeometry.rapoportZinkHomEquiv`: the `A`-points of the base change to `R` of the
  Drinfeld local model are the points of the moduli problem over `A`.

## Main results

* `TauCeti.AlgebraicGeometry.isEisensteinPair_tensorProduct`: the Eisenstein pair in `B ⊗[Z] R`.
* `TauCeti.AlgebraicGeometry.isEisensteinPoint_iff_isRapoportZinkPoint`: comparison of the moduli
  problem with that of the Eisenstein points.
* `TauCeti.AlgebraicGeometry.rapoportZinkHomEquiv_apply_of_comp`: naturality in `A`.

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
  {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A] [IsScalarTower Z R A] {d : ℕ}

/-- **The moduli problem of Rapoport and Zink.** A submodule `N` of `A ⊗[Z] D` with projective
quotient `L` of rank `d` is a point if it is stable under left multiplication by `D`, the elements
`b k` have the determinant polynomial `P` on `L`, and the Eisenstein conditions hold. The latter are
conditions on the polynomials `a i` in the action of `ϖ` on the components of `L`, that is, the
submodules on which `W` acts through `ψ i`.

The last condition is stated for `a i₀ (ϖ)` as a map from the component to `L`. If the maps `ψ i`
split `W` over `R`, then the component is a direct summand which is stable under `ϖ`, so this is
the same as the condition for the induced endomorphism of the component. -/
structure IsRapoportZinkPoint (N : G(d, A ⊗[Z] D; A)) : Prop where
  /-- `N` is stable under left multiplication by `D`. -/
  mem_invtSubmodule (x : D) :
    N.toSubmodule ∈ Module.End.invtSubmodule ((mulLeft Z x).baseChange A)
  /-- The family `b` has the determinant polynomial `P` on the quotient by `N`. -/
  quotientDetPoly_eq :
    quotientDetPoly N (fun k ↦ mulLeft Z (h.ι (b k))) (fun _ ↦ mem_invtSubmodule _) =
      MvPolynomial.map (algebraMap R A) P
  /-- `a i (ϖ)` is zero on the component of `ψ i` for `i ≠ i₀`. -/
  aeval_eq_zero (i : ι) (hi : i ≠ i₀) (l : (A ⊗[Z] D) ⧸ N.toSubmodule)
    (hl : l ∈ embeddingComponent (fun w : W ↦ N.toSubmodule.quotientLmul mem_invtSubmodule
      (algebraMap B D (algebraMap W B w))) (ψ i)) :
    aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ)) (a i) l = 0
  /-- `(a i₀ * (X - φ₀(ϖ))) (ϖ)` is zero on the component of `ψ i₀`. -/
  aeval_mul_eq_zero (l : (A ⊗[Z] D) ⧸ N.toSubmodule)
    (hl : l ∈ embeddingComponent (fun w : W ↦ N.toSubmodule.quotientLmul mem_invtSubmodule
      (algebraMap B D (algebraMap W B w))) (ψ i₀)) :
    aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ))
      (a i₀ * (X - C (algebraMap B R ϖ))) l = 0
  /-- `⋀ ^ (n + 1)` of `a i₀ (ϖ)` is zero on the component of `ψ i₀`. -/
  exteriorPower_map_eq_zero : exteriorPower.map (n + 1)
    (aeval (N.toSubmodule.quotientLmul mem_invtSubmodule (algebraMap B D ϖ)) (a i₀) ∘ₗ
      (embeddingComponent (fun w : W ↦ N.toSubmodule.quotientLmul mem_invtSubmodule
        (algebraMap B D (algebraMap W B w))) (ψ i₀)).subtype) = 0

end Definition

section Pushout

open Algebra.IsPushout (isBaseChange_includeRight)

section Action

variable {Z R B O D : Type*} [CommRing Z] [CommRing R] [CommRing B] [CommRing O] [Algebra Z R]
  [Algebra Z B] [Algebra Z O] [Algebra R O] [Algebra B O] [IsScalarTower Z R O]
  [IsScalarTower Z B O] [Algebra.IsPushout Z R B O] [Ring D] [Algebra B D] [Algebra Z D]
  [IsScalarTower Z B D] {A : Type*} [CommRing A] [Algebra R A] [Algebra Z A] [IsScalarTower Z R A]

/-- Let `O` be the pushout of `R` and `B` over `Z`, and let `N` be a submodule of
`A ⊗[R] (O ⊗[B] D)` stable under left multiplication, with corresponding submodule `N'` of
`A ⊗[Z] D`. Then `O` acts on the quotient by `N'`, and the action of an element `y` or of its
exterior power is zero if and only if it is zero on the quotient by `N`. -/
theorem exists_algHom_end_quotient {N : Submodule A (A ⊗[R] (O ⊗[B] D))}
    {N' : Submodule A (A ⊗[Z] D)}
    (hNN' : N.map ((isBaseChange_includeRight Z R B O D).cancelBaseChange A A).toLinearMap = N')
    (hN : ∀ x, N ∈ Module.End.invtSubmodule ((mulLeft R x).baseChange A))
    (hN' : ∀ x, N' ∈ Module.End.invtSubmodule ((mulLeft Z x).baseChange A)) :
    ∃ ρ : O →ₐ[R] Module.End A ((A ⊗[Z] D) ⧸ N'),
      (∀ x : B, ρ (algebraMap B O x) = N'.quotientLmul hN' (algebraMap B D x)) ∧
      (∀ y, range ((Algebra.lsmul R R (O ⊗[B] D) y).baseChange A) ≤ N ↔ ρ y = 0) ∧
      ∀ y (hy : N ≤ N.comap ((Algebra.lsmul R R (O ⊗[B] D) y).baseChange A)) (k : ℕ),
        exteriorPower.map k (N.mapQ N _ hy) = 0 ↔ exteriorPower.map k (ρ y) = 0 := by
  let e := (isBaseChange_includeRight Z R B O D).quotientEquiv hNN'
  let ρ' : O →ₐ[R] Module.End A ((A ⊗[R] (O ⊗[B] D)) ⧸ N) :=
    (N.quotientLmul hN).comp (IsScalarTower.toAlgHom R O (O ⊗[B] D))
  have hlsmul (y : O) :
      Algebra.lsmul R R (O ⊗[B] D) y = mulLeft R (algebraMap O (O ⊗[B] D) y) :=
    LinearMap.ext fun x ↦ Algebra.smul_def y x
  have hρ' (y : O) (x : A ⊗[R] (O ⊗[B] D)) : ρ' y (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((Algebra.lsmul R R (O ⊗[B] D) y).baseChange A x) := by
    rw [hlsmul]
    exact N.quotientLmul_mk hN _ x
  have hmap (y : O) :
      e.conjAlgEquiv R (ρ' y) = e.toLinearMap ∘ₗ ρ' y ∘ₗ e.symm.toLinearMap := rfl
  have hρ (y : O) : ((e.conjAlgEquiv R).toAlgHom).comp ρ' y = e.conjAlgEquiv R (ρ' y) := rfl
  refine ⟨((e.conjAlgEquiv R).toAlgHom).comp ρ', fun x ↦ ?_, fun y ↦ ?_, fun y hy k ↦ ?_⟩
  · refine LinearMap.ext fun l ↦ ?_
    obtain ⟨l, rfl⟩ := e.surjective l
    have := (isBaseChange_includeRight Z R B O D).quotientEquiv_quotientLmul hNN' hN hN'
      (algebraMap B D x) l
    refine Eq.trans ?_ this
    have hx : algebraMap O (O ⊗[B] D) (algebraMap B O x) =
        (Algebra.TensorProduct.includeRight : D →ₐ[B] O ⊗[B] D).restrictScalars Z
          (algebraMap B D x) := by
      simp [← IsScalarTower.algebraMap_apply]
    simp [e, ρ', ← hx, LinearEquiv.conjAlgEquiv_apply]
  · rw [AlgHom.comp_apply]
    refine Iff.trans ?_ (map_eq_zero_iff (e.conjAlgEquiv R) (e.conjAlgEquiv R).injective).symm
    rw [LinearMap.range_le_iff_comap, LinearMap.ext_iff, Submodule.eq_top_iff',
      (Submodule.Quotient.mk_surjective N).forall]
    refine forall_congr' fun x ↦ ?_
    rw [hρ', LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  · have h₁ : N.mapQ N _ hy = ρ' y := by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ (hρ' y x).symm)
    have h₂ :
        ρ' y = e.symm.toLinearMap ∘ₗ e.conjAlgEquiv R (ρ' y) ∘ₗ e.toLinearMap := by
      ext; simp [hmap]
    rw [h₁, hρ]
    constructor <;> intro H
    · rw [hmap, exteriorPower.map_comp, exteriorPower.map_comp, H, LinearMap.zero_comp,
        LinearMap.comp_zero]
    · rw [h₂, exteriorPower.map_comp, exteriorPower.map_comp, H, LinearMap.zero_comp,
        LinearMap.comp_zero]

end Action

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
theorem range_le_and_exteriorPower_map_eq_zero_iff_embeddingComponent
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
    (∀ i ≠ i₀, ∀ l ∈ embeddingComponent (fun w : W ↦ N'.quotientLmul hN'
        (algebraMap B D (algebraMap W B w))) (ψ i),
      aeval (N'.quotientLmul hN' (algebraMap B D hB.root)) (a i) l = 0) ∧
    (∀ l ∈ embeddingComponent (fun w : W ↦ N'.quotientLmul hN'
        (algebraMap B D (algebraMap W B w))) (ψ i₀),
      aeval (N'.quotientLmul hN' (algebraMap B D hB.root))
        (a i₀ * (X - C (algebraMap B R hB.root))) l = 0) ∧
    exteriorPower.map k
      (aeval (N'.quotientLmul hN' (algebraMap B D hB.root)) (a i₀) ∘ₗ
        (embeddingComponent (fun w : W ↦ N'.quotientLmul hN'
          (algebraMap B D (algebraMap W B w))) (ψ i₀)).subtype) = 0 := by
  classical
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := exists_algHom_end_quotient hNN' hN hN'
  let ρ' := ρ.comp E.symm.toAlgHom
  have hρ' (y : O) : ρ y = ρ' (E y) := (congrArg ρ (E.symm_apply_apply y)).symm
  have hW (w : W) : ρ' (fun i ↦ .of _ (ψ i w)) =
      N'.quotientLmul hN' (algebraMap B D (algebraMap W B w)) := by
    rw [← hρ, hρ', halg]
    congr 1
    ext i
    simp
  have hroot : ρ' (fun i ↦ .root _) =
      N'.quotientLmul hN' (algebraMap B D hB.root) := by
    rw [← hρ, hρ', halg]
    congr 1
    ext i
    simp
  rw [← funext hW, ← hroot, hρ₁, hρ₂, hρ', hρ', map_mul,
    apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single ρ' _ hv]
  simp only [hu, hv₀, ← map_mul, apply_single_mk_eq_zero_iff ρ' hψ,
    exteriorPower_map_apply_single_mk_eq_zero_iff ρ' hψ]

/-- **The Rapoport–Zink points are the Eisenstein points.** Let `O` be the pushout of `R` and
`B = W[X] ⧸ (Q)` over `Z`, identified by `E` with the product of the rings `R[X] ⧸ (ψ i Q)`, and let
`(u, v)` be an Eisenstein pair in `O` with components `u i = a i`, `v i₀ = X - φ₀(ϖ)` and `v i = 1`
for `i ≠ i₀`. Then a submodule of `A ⊗[R] (O ⊗[B] D)` is an Eisenstein point if and only if the
corresponding submodule of `A ⊗[Z] D` is a point of the moduli problem of Rapoport and Zink. -/
theorem isEisensteinPoint_iff_isRapoportZinkPoint [Algebra O R]
    (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ)))
    (E : O ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)))
    (halg : ∀ x, E (algebraMap B O x) = hB.toPiAdjoinRoot ψ x) {u v : O}
    (hE : IsEisensteinPair R u v) (hu : ∀ i, E u i = AdjoinRoot.mk _ (a i))
    (hv₀ : E v i₀ = AdjoinRoot.mk _ (X - C (algebraMap B R hB.root))) (hv : ∀ i ≠ i₀, E v i = 1)
    (N : G(n + r, A ⊗[R] (O ⊗[B] D); A)) :
    IsEisensteinPoint hE (h.baseChange O) (fun k ↦ 1 ⊗ₜ b k) N ↔
      IsRapoportZinkPoint h b hB.root ψ i₀ a (eisensteinDetPoly hE (h.baseChange O)
        fun k ↦ 1 ⊗ₜ b k) ((isBaseChange_includeRight Z R B O D).grassmannianEquiv A N) := by
  set N' := (isBaseChange_includeRight Z R B O D).grassmannianEquiv A N
  have hNN' := ((isBaseChange_includeRight Z R B O D).toSubmodule_grassmannianEquiv N).symm
  have hstab := (isBaseChange_includeRight Z R B O D)
    |>.forall_map_cancelBaseChange_mem_invtSubmodule_iff N.toSubmodule
  rw [hNN'] at hstab
  have key hN hN' := range_le_and_exteriorPower_map_eq_zero_iff_embeddingComponent hB a hψ E halg
    hu hv₀ hv hNN' hN hN' (n + 1)
  have hdet hN hN' := (isBaseChange_includeRight Z R B O D).quotientDetPoly_grassmannianEquiv N
    (fun k ↦ h.ι (b k)) hN hN'
  constructor
  · intro H
    have hN' := hstab.2 H.mem_invtSubmodule
    obtain ⟨h₁, h₂, h₃⟩ :=
      (key H.mem_invtSubmodule hN').1 ⟨H.range_le, H.exteriorPower_map_eq_zero⟩
    refine ⟨hN', ?_, h₁, h₂, h₃⟩
    rw [hdet H.mem_invtSubmodule hN', ← H.quotientDetPoly_eq]
    simp
  · intro H
    have hN := hstab.1 H.mem_invtSubmodule
    obtain ⟨h₁, h₂⟩ := (key hN H.mem_invtSubmodule).2
      ⟨H.aeval_eq_zero, H.aeval_mul_eq_zero, H.exteriorPower_map_eq_zero⟩
    refine ⟨hN, ?_, h₁, h₂⟩
    rw [← H.quotientDetPoly_eq, hdet hN H.mem_invtSubmodule]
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

variable (Z B R) in
/-- The algebra structure of `R` over `B ⊗[Z] R` given by `x ⊗ r ↦ x r`, for a `B`-algebra `R`. -/
@[instance_reducible]
noncomputable def algebraTensorSelf : Algebra (B ⊗[Z] R) R :=
  (Algebra.TensorProduct.lift (Algebra.ofId B R) (.id Z R) fun _ _ ↦ .all ..).toAlgebra

attribute [local instance] algebraTensorSelf

/-- The structure map of `TauCeti.AlgebraicGeometry.algebraTensorSelf` is `x ⊗ r ↦ x r`. -/
theorem algebraMap_algebraTensorSelf_tmul (x : B) (r : R) :
    algebraMap (B ⊗[Z] R) R (x ⊗ₜ r) = algebraMap B R x * r := by
  simp [RingHom.algebraMap_toAlgebra, Algebra.ofId_apply]

/-- The composite `R → B ⊗[Z] R → R` is the identity. -/
theorem isScalarTower_algebraTensorSelf_right : IsScalarTower R (B ⊗[Z] R) R :=
  .of_algebraMap_eq fun r ↦ by
    rw [Algebra.TensorProduct.right_algebraMap_apply, algebraMap_algebraTensorSelf_tmul, map_one,
      one_mul, Algebra.algebraMap_self_apply]

/-- The composite `B → B ⊗[Z] R → R` is the structure map of the `B`-algebra `R`. -/
theorem isScalarTower_algebraTensorSelf_left : IsScalarTower B (B ⊗[Z] R) R :=
  .of_algebraMap_eq fun x ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, algebraMap_algebraTensorSelf_tmul, mul_one,
      Algebra.algebraMap_self_apply]

attribute [local instance] isScalarTower_algebraTensorSelf_right
  isScalarTower_algebraTensorSelf_left

/-- The isomorphism of `B ⊗[Z] R` with the product of the rings `R[X] ⧸ (ψ i Q)`, for
`B = W[X] ⧸ (Q)` and maps `ψ i` which split `W` over `R`. -/
noncomputable def rapoportZinkSplitting :
    B ⊗[Z] R ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)) :=
  (Algebra.TensorProduct.commRight Z R B).symm.trans (hB.tensorAlgEquivPi hψ)

omit [Algebra B R] [IsScalarTower Z B R] [DecidableEq ι] in
/-- On `B` the isomorphism `TauCeti.AlgebraicGeometry.rapoportZinkSplitting` applies the maps `ψ i`
to the coefficients of polynomials. -/
theorem rapoportZinkSplitting_algebraMap (x : B) :
    rapoportZinkSplitting hB hψ (algebraMap B (B ⊗[Z] R) x) = hB.toPiAdjoinRoot ψ x := by
  simp [rapoportZinkSplitting, Algebra.TensorProduct.algebraMap_apply]

include hi₀ ha hdvd hdvd₀ in
/-- **The Eisenstein pair of a rank function.** Let the monic polynomials `a i` be such that `a i`
divides `ψ i (Q)` for `i ≠ i₀`, and `a i₀ * (X - φ₀(ϖ))` divides `ψ i₀ (Q)`. Under the isomorphism
of `B ⊗[Z] R` with the product of the rings `R[X] ⧸ (ψ i Q)`, the class of the family `a` and the
element with component `X - φ₀(ϖ)` at `i₀` and `1` elsewhere form an Eisenstein pair. -/
theorem isEisensteinPair_tensorProduct :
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
  · -- the structure map is the evaluation of the component `i₀` at the image of the root
    have hroot : (Q.map (ψ i₀ : W →+* R)).eval₂ (.id R) (algebraMap B R hB.root) = 0 := by
      obtain ⟨c, hc⟩ := hdvd₀
      simp [hc]
    let θ : AdjoinRoot (Q.map (ψ i₀ : W →+* R)) →+* R := AdjoinRoot.lift _ _ hroot
    have hθ (g : R[X]) : θ (AdjoinRoot.mk _ g) = g.eval (algebraMap B R hB.root) := by
      simp [θ, AdjoinRoot.lift_mk, Polynomial.eval₂_id]
    have key (y : B ⊗[Z] R) : θ (E y i₀) = algebraMap (B ⊗[Z] R) R y := by
      induction y with
      | add x y hx hy => rw [map_add, Pi.add_apply, map_add, hx, hy, map_add]
      | tmul x r =>
        obtain ⟨g, rfl⟩ := hB.map_surjective x
        have hg : (g.map (ψ i₀ : W →+* R)).eval (algebraMap B R hB.root) =
            algebraMap B R (hB.map g) := by
          rw [Polynomial.eval_map, ← hB.aeval_root_eq_map, Polynomial.aeval_def,
            Polynomial.hom_eval₂]
          congr 1
          ext w
          simp [hi₀]
        have hE' : E (hB.map g ⊗ₜ r) i₀ =
            AdjoinRoot.mk _ (C r * g.map (ψ i₀ : W →+* R)) := by
          simp [E, rapoportZinkSplitting, Algebra.smul_def]
        rw [hE', hθ, Polynomial.eval_mul, Polynomial.eval_C, hg,
          algebraMap_algebraTensorSelf_tmul, mul_comm]
    rw [← hE, ← key, AlgEquiv.apply_symm_apply, hθ]

omit [Algebra B R] [IsScalarTower Z B R] [DecidableEq ι] in
include ha in
/-- The quotient of `B ⊗[Z] R` by the class of the family `a` has rank `∑ᶠ i, deg (a i)` over
`R`. -/
theorem rankAtStalk_tensorProduct_quotient (hdvd' : ∀ i, a i ∣ Q.map (ψ i : W →+* R))
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) ((B ⊗[Z] R) ⧸ Ideal.span
      {(rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)}) p =
        ∑ᶠ i, (a i).natDegree := by
  have : Nontrivial R := p.nontrivial
  have (i : ι) : Module.Finite R (AdjoinRoot (a i)) := (ha i).finite_adjoinRoot
  have (i : ι) : Module.Free R (AdjoinRoot (a i)) := (ha i).free_adjoinRoot
  let e : ((B ⊗[Z] R) ⧸ Ideal.span
      {(rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)}) ≃ₐ[R]
        ∀ i, AdjoinRoot (a i) :=
    (Ideal.quotientEquivAlg _ (Ideal.span {fun i ↦ AdjoinRoot.mk _ (a i)})
      (rapoportZinkSplitting hB hψ) (by simp [Ideal.map_span])).trans
        (AdjoinRoot.quotientSpanPiAlgEquiv R hdvd')
  rw [Module.rankAtStalk_eq_of_equiv e.toLinearEquiv, Module.rankAtStalk_pi]
  refine finsum_congr fun i ↦ ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact finrank_quotient_span_eq_natDegree' (ha i)

omit [Algebra Z D] [IsScalarTower Z B D] [DecidableEq ι] in
include h hi₀ ha hdvd hdvd₀ in
/-- If `B'` has rank `n` over `B`, then the quotient of `(B ⊗[Z] R) ⊗[B] D` by the class of the
family `a` has rank `n ^ 2 * ∑ᶠ i, deg (a i)` over `R`. -/
theorem rankAtStalk_tensorProduct_quotient_range_lsmul
    (hn : ∀ q, Module.rankAtStalk (R := B) B' q = n) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (((B ⊗[Z] R) ⊗[B] D) ⧸ range (Algebra.lsmul R R
      ((B ⊗[Z] R) ⊗[B] D) ((rapoportZinkSplitting hB hψ).symm fun i ↦ AdjoinRoot.mk _ (a i)))) p =
        n ^ 2 * ∑ᶠ i, (a i).natDegree := by
  classical
  have hE := isEisensteinPair_tensorProduct hB hψ hi₀ ha hdvd hdvd₀
  have := h.moduleFinite
  have := h.moduleProjective
  have hD (q : PrimeSpectrum B) : Module.rankAtStalk (R := B) D q = n ^ 2 := by
    rw [Module.rankAtStalk_eq_of_equiv h.coord, Module.rankAtStalk_pi]
    simp [hn, finsum_eq_sum_of_fintype, sq]
  rw [hE.rankAtStalk_quotient_range_lsmul _ (m := n ^ 2) (fun q ↦ by
    rw [Module.rankAtStalk_baseChange, hD])]
  refine congrArg _ (rankAtStalk_tensorProduct_quotient hB hψ ha (fun i ↦ ?_) p)
  obtain rfl | hi := eq_or_ne i i₀
  exacts [dvd_of_mul_right_dvd hdvd₀, hdvd i hi]

/-- The determinant polynomial in the moduli problem of Rapoport and Zink: the determinant
polynomial over `R` of the family `b` on the quotient of `(B ⊗[Z] R) ⊗[B] D` by the class of the
family `a`, times the one of `b` on `B'` with coefficients mapped to `R` by `φ₀`. -/
noncomputable def rapoportZinkDetPoly : MvPolynomial κ R :=
  eisensteinDetPoly (isEisensteinPair_tensorProduct hB hψ hi₀ ha hdvd hdvd₀)
    (h.baseChange (B ⊗[Z] R)) fun k ↦ 1 ⊗ₜ b k

variable (Z R) in
/-- The base changes to `R` along `B ⊗[Z] R → R` of the Drinfeld local model of `(B ⊗[Z] R) ⊗[B] D`
and along `B → R` of the Drinfeld local model of `D` are isomorphic. -/
noncomputable def eisensteinModelIso :
    eisensteinModel R (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k) ≅ eisensteinModel R h b :=
  eqToIso (by rw [eisensteinModel, ← baseChange_drinfeldDatum]) ≪≫
    (drinfeldDatum h b).baseChangeBaseChangeIso (B ⊗[Z] R) R

omit [Module.Finite B B'] [Module.Projective B B'] [Fintype κ] [Algebra B R]
  [IsScalarTower Z B R] in
/-- If `1` is a combination of the elements `b k` in `D`, then it is one in the base change. -/
theorem one_mem_span_range_baseChange_ι
    (hb₁ : 1 ∈ Submodule.span Z (Set.range fun k ↦ h.ι (b k))) :
    1 ∈ Submodule.span R (Set.range fun k ↦ (h.baseChange (B ⊗[Z] R)).ι (1 ⊗ₜ b k)) := by
  have := Submodule.mem_map_of_mem (f := ((Algebra.TensorProduct.includeRight :
    D →ₐ[B] (B ⊗[Z] R) ⊗[B] D).restrictScalars Z).toLinearMap) hb₁
  rw [Submodule.map_span, ← Set.range_comp] at this
  simpa [Function.comp_def, Algebra.TensorProduct.one_def] using
    Submodule.span_le_restrictScalars Z R _ this

variable (hn : ∀ q, Module.rankAtStalk (R := B) B' q = n) (hb : Algebra.adjoin B (Set.range b) = ⊤)
  (hb₁ : 1 ∈ Submodule.span Z (Set.range fun k ↦ h.ι (b k)))

/-- **The moduli problem of Rapoport and Zink is representable.** The points over an `R`-algebra `A`
of the base change along `φ₀ : B → R` of the Drinfeld local model of `D` are the submodules of
`A ⊗[Z] D` which satisfy the determinant condition and the Eisenstein conditions. The bijection is
natural in `A` (`TauCeti.AlgebraicGeometry.rapoportZinkHomEquiv_apply_of_comp`). -/
noncomputable def rapoportZinkHomEquiv {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A] :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) ≃
      {N : G(n + n ^ 2 * ∑ᶠ i, (a i).natDegree, A ⊗[Z] D; A) //
        IsRapoportZinkPoint h b hB.root ψ i₀ a
          (rapoportZinkDetPoly h b hB hψ hi₀ ha hdvd hdvd₀) N} :=
  (eisensteinModelIso Z R h b).symm.homToEquiv.trans <|
    (eisensteinHomEquiv (isEisensteinPair_tensorProduct hB hψ hi₀ ha hdvd hdvd₀)
      (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k)
      (rankAtStalk_tensorProduct_quotient_range_lsmul h hB hψ hi₀ ha hdvd hdvd₀ hn)
      (by simpa only [← Set.range_comp, Function.comp_def] using
        Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := B ⊗[Z] R) _ hb)
      (one_mem_span_range_baseChange_ι h b hb₁)).trans <|
    ((Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D).grassmannianEquiv
      A).subtypeEquiv fun N ↦ isEisensteinPoint_iff_isRapoportZinkPoint h b hB a hψ.surjective
        (rapoportZinkSplitting hB hψ) (rapoportZinkSplitting_algebraMap hB hψ) _ (by simp)
        (by simp) (fun i hi ↦ by simp [hi]) N

/-- The submodule of `A ⊗[Z] D` of a morphism `g : Spec A → eisensteinModel R h b` is the image of
the Eisenstein point of `g` under `A ⊗[R] ((B ⊗[Z] R) ⊗[B] D) ≃ A ⊗[Z] D`. -/
theorem rapoportZinkHomEquiv_apply_val {A : Type u} [CommRing A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) :
    (rapoportZinkHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g).val =
      (Algebra.IsPushout.isBaseChange_includeRight Z R B (B ⊗[Z] R) D).grassmannianEquiv A
        (eisensteinHomEquiv (isEisensteinPair_tensorProduct hB hψ hi₀ ha hdvd hdvd₀)
          (h.baseChange (B ⊗[Z] R)) (fun k ↦ 1 ⊗ₜ b k)
          (rankAtStalk_tensorProduct_quotient_range_lsmul h hB hψ hi₀ ha hdvd hdvd₀ hn)
          (by simpa only [← Set.range_comp, Function.comp_def] using
            Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := B ⊗[Z] R) _ hb)
          (one_mem_span_range_baseChange_ι h b hb₁) (g ≫ (eisensteinModelIso Z R h b).inv)).val :=
  (rfl)

/-- The bijection `TauCeti.AlgebraicGeometry.rapoportZinkHomEquiv` is natural in `A`. -/
theorem rapoportZinkHomEquiv_apply_of_comp {A A' : Type u} [CommRing A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A] [CommRing A'] [Algebra R A'] [Algebra Z A'] [IsScalarTower Z R A']
    (f : A →ₐ[R] A')
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A'))) ⟶ eisensteinModel R h b)
    (hg : Spec.map (CommRingCat.ofHom (f : A →+* A')) ≫ g.left = g'.left) :
    (rapoportZinkHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g').val =
      map (f.restrictScalars Z)
        (rapoportZinkHomEquiv h b hB hψ hi₀ ha hdvd hdvd₀ hn hb hb₁ g).val := by
  rw [rapoportZinkHomEquiv_apply_val, rapoportZinkHomEquiv_apply_val,
    ← IsBaseChange.grassmannianEquiv_map]
  congr 1
  refine eisensteinHomEquiv_apply_of_comp _ _ _ _ _ _ f _ _ ?_
  rw [Over.comp_left, Over.comp_left, reassoc_of% hg]

end Model

end TauCeti.AlgebraicGeometry
