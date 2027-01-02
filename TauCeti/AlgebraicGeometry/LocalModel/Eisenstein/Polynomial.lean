/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Pair

import TauCeti.RingTheory.AdjoinRoot.QuotientSpan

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
products `a i` and `c i`. The product of the rings `R[X] ⧸ (p i)` is then the base change to `R` of
the ring of integers of `F`, by `IsAdjoinRoot.bijective_productLeftAlgHom_toPiAdjoinRoot`.

The Eisenstein conditions of Rapoport and Zink are stated for each index `i` separately. By
`AlgHom.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single` in
`TauCeti.LinearAlgebra.ExteriorPower.Pi`,
`AlgHom.apply_single_eq_zero_iff_forall_mem_actionEigenspace` in
`TauCeti.LinearAlgebra.Eigenspace.Action` and
`AlgHom.exteriorPower_map_apply_single_eq_zero_iff_actionEigenspace`, they are equivalent to the two
conditions `u v = 0` and `⋀ ^ k u = 0` on the whole quotient.

## Main results

* `TauCeti.isEisensteinPair_adjoinRoot`: the Eisenstein pair of a family of factorizations.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

open Polynomial

namespace TauCeti

variable {R ι : Type*} [CommRing R] [Finite ι] {i₀ : ι}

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
  let e := (AdjoinRoot.quotientSpanPiAlgEquiv R hap).toLinearEquiv
  have hmem (f : ι → R[X]) : (fun i ↦ AdjoinRoot.mk (p i) (f i)) ∈
      Ideal.span {fun i ↦ AdjoinRoot.mk (p i) (q i)} ↔ ∀ i, q i ∣ f i := by
    rw [← Ideal.pi_span, Ideal.mem_pi]
    exact forall_congr' fun i ↦ AdjoinRoot.mk_mem_span_mk_iff (hqp i)
  -- every element of the product is the class of a family of polynomials
  have hmk (y : ∀ i, AdjoinRoot (p i)) :
      ∃ f : ι → R[X], (fun i ↦ AdjoinRoot.mk (p i) (f i)) = y :=
    Function.Surjective.piMap (fun _ ↦ AdjoinRoot.mk_surjective) y
  refine ⟨?_, fun {y} hy ↦ ?_, .equiv e.symm, .of_equiv e.symm⟩ <;>
    [ext y; skip] <;> obtain ⟨f, rfl⟩ := hmk y
  · rw [RingHom.mem_ker, heval, hmem]
    refine ⟨fun hf i ↦ ?_, fun hf ↦ dvd_iff_isRoot.1 (hq₀ ▸ hf i₀)⟩
    obtain rfl | hi := eq_or_ne i i₀
    exacts [hq₀ ▸ dvd_iff_isRoot.2 hf, hq i hi ▸ one_dvd _]
  · refine (hmem f).2 fun i ↦ ?_
    have hi : AdjoinRoot.mk (p i) (a i * f i) = 0 := by simpa using congr_fun hy i
    obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_zero.1 hi
    exact ⟨c i * w, (ha i).isRegular.left (by linear_combination hw + w * hp i)⟩

end TauCeti
