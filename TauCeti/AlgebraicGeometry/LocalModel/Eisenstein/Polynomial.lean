/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Pair

import Mathlib.Algebra.Divisibility.Prod
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Eisenstein pairs from factorizations of polynomials

Let `p i`, for `i` in a finite type `ι`, be polynomials over `R` with factorizations
`p i = q i * a i * c i`. Assume that every `a i` is monic, that `q i₀ = X - x` for one index `i₀`,
and that `q i = 1` for the others. In the product `O` of the rings `R[X] ⧸ (p i)`, with the map
`O → R` which evaluates the component `i₀` at `x`, the classes of `a` and `q` form an Eisenstein
pair (`TauCeti.isEisensteinPair_adjoinRoot`).

This is the situation of Rapoport and Zink. There `R` is the ring of integers of a large enough
extension of a nonarchimedean local field `F₀`, the index `i` runs through the embeddings of the
maximal unramified subextension of a finite extension `F` of `F₀`, and `p i` is the image under `i`
of the minimal polynomial of a uniformizer of `F`. It is the product of the linear factors of the
embeddings of `F` which extend `i`. The rank function takes the value `1` at one embedding, whose
linear factor is `q i₀`, and the values `n` and `0` at the others, whose linear factors have the
products `a i` and `c i`. These identifications are not made here.

The Eisenstein conditions of Rapoport and Zink are stated for each index `i` separately.
`TauCeti.range_le_and_exteriorPower_map_eq_zero_iff` shows that, over a product of rings, they are
equivalent to the two conditions `u v = 0` and `⋀ ^ k u = 0` on the whole quotient.

## Main results

* `TauCeti.isEisensteinPair_adjoinRoot`: the Eisenstein pair of a family of factorizations.
* `TauCeti.range_le_and_exteriorPower_map_eq_zero_iff`: the Eisenstein conditions on the components
  of a product of rings, in terms of the product.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

open Polynomial TensorProduct LinearMap

namespace TauCeti

variable {R ι : Type*} [CommRing R] [Finite ι] [DecidableEq ι] {i₀ : ι}

omit [Finite ι] [DecidableEq ι] in
/-- Every element of a product of rings `R[X] ⧸ (p i)` is the class of a family of polynomials. -/
private theorem exists_mk_eq {p : ι → R[X]} (y : ∀ i, AdjoinRoot (p i)) :
    ∃ f : ι → R[X], (fun i ↦ AdjoinRoot.mk (p i) (f i)) = y := by
  choose f hf using fun i ↦ AdjoinRoot.mk_surjective (y i)
  exact ⟨f, funext hf⟩

omit [Finite ι] [DecidableEq ι] in
/-- For divisors `q i` of `p i`, the class of a family `f` of polynomials in the product of the
rings `R[X] ⧸ (p i)` is a multiple of the class of `q` if and only if `q i` divides `f i` for all
`i`. -/
private theorem mk_mem_span_mk_iff {p q : ι → R[X]} (hq : ∀ i, q i ∣ p i) (f : ι → R[X]) :
    (fun i ↦ AdjoinRoot.mk (p i) (f i)) ∈ Ideal.span {fun i ↦ AdjoinRoot.mk (p i) (q i)} ↔
      ∀ i, q i ∣ f i := by
  rw [Ideal.mem_span_singleton, pi_dvd_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, map_dvd _⟩
  obtain ⟨z, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hz
  exact (dvd_sub_left (dvd_mul_right _ _)).1 ((hq i).trans hz)

/-- The quotient by the kernel of a surjective algebra homomorphism is linearly equivalent to its
codomain. The kernel is given by its elements, so that the ideal need not be unfolded. -/
private theorem nonempty_quotient_equiv {S T : Type*} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] {φ : S →ₐ[R] T} (hφ : Function.Surjective φ) {I : Ideal S}
    (hI : ∀ y, y ∈ I ↔ φ y = 0) : Nonempty ((S ⧸ I) ≃ₗ[R] T) := by
  obtain rfl : I = RingHom.ker φ.toRingHom := Ideal.ext hI
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective hφ).toLinearEquiv⟩

omit [Finite ι] [DecidableEq ι] in
/-- For divisors `a i` of `p i`, the quotient of the product of the rings `R[X] ⧸ (p i)` by the
class of `a` is the product of the rings `R[X] ⧸ (a i)`. -/
private theorem nonempty_quotient_span_mk_equiv {p a : ι → R[X]} (ha : ∀ i, a i ∣ p i) :
    Nonempty (((∀ i, AdjoinRoot (p i)) ⧸ Ideal.span {fun i ↦ AdjoinRoot.mk (p i) (a i)}) ≃ₗ[R]
      ∀ i, AdjoinRoot (a i)) := by
  let φ : (∀ i, AdjoinRoot (p i)) →ₐ[R] ∀ i, AdjoinRoot (a i) :=
    AlgHom.pi fun i ↦ (AdjoinRoot.algHomOfDvd R (p i) (a i) (ha i)).comp (Pi.evalAlgHom R _ i)
  have hφ (f : ι → R[X]) :
      φ (fun i ↦ AdjoinRoot.mk (p i) (f i)) = fun i ↦ AdjoinRoot.mk (a i) (f i) := by
    ext i
    simp [φ]
  have hs : Function.Surjective φ := fun y ↦ by
    obtain ⟨f, rfl⟩ := exists_mk_eq y
    exact ⟨_, hφ f⟩
  refine nonempty_quotient_equiv hs fun y ↦ ?_
  obtain ⟨f, rfl⟩ := exists_mk_eq y
  rw [mk_mem_span_mk_iff ha, hφ, funext_iff]
  exact forall_congr' fun i ↦ AdjoinRoot.mk_eq_zero.symm

omit [DecidableEq ι] in
/-- **The Eisenstein pair of a family of factorizations.** Let `p i = q i * a i * c i` be
polynomials over `R` with all `a i` monic, `q i₀ = X - x` and `q i = 1` for `i ≠ i₀`. If the product
of the rings `R[X] ⧸ (p i)` maps to `R` by evaluating the component `i₀` at `x`, then the classes of
`a` and `q` form an Eisenstein pair. -/
theorem isEisensteinPair_adjoinRoot {x : R} {p q a c : ι → R[X]}
    (hp : ∀ i, p i = q i * a i * c i) (hq₀ : q i₀ = X - C x) (hq : ∀ i ≠ i₀, q i = 1)
    (ha : ∀ i, (a i).Monic) [Algebra (∀ i, AdjoinRoot (p i)) R]
    (heval : ∀ f : ι → R[X], algebraMap (∀ i, AdjoinRoot (p i)) R
      (fun i ↦ AdjoinRoot.mk (p i) (f i)) = (f i₀).eval x) :
    IsEisensteinPair R (fun i ↦ AdjoinRoot.mk (p i) (a i))
      (fun i ↦ AdjoinRoot.mk (p i) (q i)) := by
  have hqp (i : ι) : q i ∣ p i := ⟨a i * c i, by rw [hp, mul_assoc]⟩
  have hap (i : ι) : a i ∣ p i := ⟨q i * c i, by rw [hp]; ring⟩
  have (i : ι) : Module.Finite R (AdjoinRoot (a i)) := (ha i).finite_adjoinRoot
  have (i : ι) : Module.Free R (AdjoinRoot (a i)) := (ha i).free_adjoinRoot
  obtain ⟨e⟩ := nonempty_quotient_span_mk_equiv hap
  refine ⟨?_, fun {y} hy ↦ ?_, .equiv e.symm, .of_equiv e.symm⟩ <;>
    [ext y; skip] <;> obtain ⟨f, rfl⟩ := exists_mk_eq y
  · rw [RingHom.mem_ker, heval, mk_mem_span_mk_iff hqp]
    refine ⟨fun hf i ↦ ?_, fun hf ↦ dvd_iff_isRoot.1 (hq₀ ▸ hf i₀)⟩
    obtain rfl | hi := eq_or_ne i i₀
    exacts [hq₀ ▸ dvd_iff_isRoot.2 hf, hq i hi ▸ one_dvd _]
  · refine (mk_mem_span_mk_iff hqp f).2 fun i ↦ ?_
    have hi : AdjoinRoot.mk (p i) (a i * f i) = 0 := by simpa using congr_fun hy i
    obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_zero.1 hi
    exact ⟨c i * w, (ha i).isRegular.left (by linear_combination hw + w * hp i)⟩

section Components

variable {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] {P : Type*} [AddCommGroup P]
  [Module R P] [Module (∀ i, S i) P] [IsScalarTower R (∀ i, S i) P] {A : Type*} [CommRing A]
  [Algebra R A]

/-- **The Eisenstein conditions on components.** Let `P` be a module over a product of rings `S i`,
let `v` be a family with `v i = 1` for `i ≠ i₀`, and let `N` be a submodule of `A ⊗[R] P` stable
under the product. Then `u v` acts as zero on the quotient by `N` and the `k`-th exterior power of
`u` vanishes on it if and only if the same holds for the components at `i₀`, and the component of
`u` at every other index acts as zero on the quotient. -/
theorem range_le_and_exteriorPower_map_eq_zero_iff {u v : ∀ i, S i} (hv : ∀ i ≠ i₀, v i = 1)
    {N : Submodule A (A ⊗[R] P)}
    (hN : ∀ y : ∀ i, S i, N ≤ N.comap ((Algebra.lsmul R R P y).baseChange A)) (k : ℕ) :
    (range ((Algebra.lsmul R R P (u * v)).baseChange A) ≤ N ∧
      exteriorPower.map k (N.mapQ N ((Algebra.lsmul R R P u).baseChange A) (hN u)) = 0) ↔
    (∀ i ≠ i₀, range ((Algebra.lsmul R R P (Pi.single i (u i))).baseChange A) ≤ N) ∧
      range ((Algebra.lsmul R R P (Pi.single i₀ (u i₀ * v i₀))).baseChange A) ≤ N ∧
      exteriorPower.map k (N.mapQ N ((Algebra.lsmul R R P (Pi.single i₀ (u i₀))).baseChange A)
        (hN _)) = 0 := by
  have := Fintype.ofFinite ι
  let ρ : (∀ i, S i) →ₐ[R] Module.End A (A ⊗[R] P) :=
    (Module.End.baseChangeHom R A P).comp (Algebra.lsmul R R P)
  -- by definition, since `Module.End.baseChangeHom` is `LinearMap.baseChange`
  have hρ (y : ∀ i, S i) : (Algebra.lsmul R R P y).baseChange A = ρ y := rfl
  simp only [hρ] at hN ⊢
  have hsum (y : ∀ i, S i) : ρ y = ∑ i, ρ (Pi.single i (y i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  -- the condition `ρ y ≤ N` can be tested on the components of `y`
  have hcomp (y : ∀ i, S i) : range (ρ y) ≤ N ↔ ∀ i, range (ρ (Pi.single i (y i))) ≤ N := by
    refine ⟨fun H i ↦ ?_, fun H ↦ ?_⟩
    · rw [show Pi.single i (y i) = y * Pi.single i 1 by
        rw [← Pi.single_mul_right, mul_one], map_mul, Module.End.mul_eq_comp]
      exact (range_comp_le_range _ _).trans H
    · rintro _ ⟨m, rfl⟩
      rw [hsum, LinearMap.sum_apply]
      exact sum_mem fun i _ ↦ H i ⟨m, rfl⟩
  have hsub (H : ∀ i ≠ i₀, range (ρ (Pi.single i (u i))) ≤ N) :
      N.mapQ N (ρ u) (hN u) = N.mapQ N (ρ (Pi.single i₀ (u i₀))) (hN _) := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [Submodule.Quotient.eq, hsum, LinearMap.sum_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
    exact sum_mem fun i hi ↦ H i (Finset.ne_of_mem_erase hi) ⟨m, rfl⟩
  have huv (i : ι) (hi : i ≠ i₀) : (u * v) i = u i := by simp [hv i hi]
  constructor
  · rintro ⟨h₁, h₂⟩
    have H := (hcomp _).1 h₁
    have H' : ∀ i ≠ i₀, range (ρ (Pi.single i (u i))) ≤ N := fun i hi ↦ huv i hi ▸ H i
    exact ⟨H', H i₀, hsub H' ▸ h₂⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(hcomp _).2 fun i ↦ ?_, (hsub h₁).symm ▸ h₃⟩
    obtain rfl | hi := eq_or_ne i i₀
    exacts [h₂, (huv i hi).symm ▸ h₁ i hi]

end Components

end TauCeti
