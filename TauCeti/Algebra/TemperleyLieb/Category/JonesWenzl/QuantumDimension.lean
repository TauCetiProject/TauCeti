/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Classification
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Pivotal
import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
import TauCeti.Algebra.TemperleyLieb.QuantumDimension

/-!
# The quantum dimensions of the Jones–Wenzl objects

The Temperley–Lieb category with loop value `δ` is spherical, for the pivotal structure given by the
identities, and so are its idempotent completion and its additive and idempotent envelope. This file
computes the quantum dimension of the Jones–Wenzl object `X_n` as the quantum integer `[n + 1]`,
normalized by `[2] = δ`. This only needs that `[1], …, [n]` are units. So `X_n` has dimension zero
if moreover `[n + 1] = 0`, as happens at a root of unity.

With the pivotal structure twisted by the parity of the number of points, the dimension of `of n`
is multiplied by `(-1) ^ n` (`TauCeti.TLCat.quantumDim_parityAut_smul`); this file does not treat
that structure on the envelope.

## Main results

* `TauCeti.TLCat.trace_jonesWenzlHom`: the trace of the Jones–Wenzl projection.
* `TauCeti.TLCat.quantumDim_jonesWenzlObj`: the dimension of `X_n` in the idempotent completion.
* `TauCeti.TLCat.quantumDim_toEnvelope_jonesWenzlObj`: the dimension of `X_n` in the envelope, and
  `TauCeti.TLCat.quantumDim_toEnvelope_jonesWenzlObj_eq_zero`: it is zero if `[n + 1] = 0`.
* `TauCeti.TLCat.quantumDim_genericJonesWenzl`: the dimension of `X_n` in the envelope, when all
  `[k]` with `k > 0` are units.

## References

* H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada 9 (1987), 5–9.
* L. H. Kauffman and S. L. Lins, *Temperley–Lieb Recoupling Theory and Invariants of
  3-Manifolds*, Annals of Mathematics Studies 134, Princeton University Press, 1994.
-/

public section

open CategoryTheory MonoidalCategory Idempotents

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- **The trace of the Jones–Wenzl projection `f_n` is `[n + 1]`**, when `[1], …, [n]` are units. -/
@[simp]
theorem trace_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    trace (jonesWenzlHom δ n) = qInt R δ (n + 1) • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [← asHom_toTLAlg_jonesWenzl, trace_asHom]
  exact congrArg (· • _) (isMarkovTrace_trace_comp_toTLAlg.map_jonesWenzl n h)

/-- **The quantum dimension of the Jones–Wenzl object `X_n` is `[n + 1]`**, in the idempotent
completion of the Temperley–Lieb category, when `[1], …, [n]` are units. -/
@[simp]
theorem quantumDim_jonesWenzlObj (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    quantumDim (jonesWenzlObj n h) =
      qInt R δ (n + 1) • 𝟙 (𝟙_ (Karoubi (TLCat R δ))) := by
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.smul_f, Karoubi.id_f, Karoubi.tensorUnit_p]
  exact (Karoubi.quantumDim_f _).trans
    ((congrArg trace (jonesWenzlObj_p h)).trans (trace_jonesWenzlHom h))

/-- **The quantum dimension of the Jones–Wenzl object `X_n` is `[n + 1]`**, in the additive and
idempotent envelope of the Temperley–Lieb category, when `[1], …, [n]` are units. -/
@[simp]
theorem quantumDim_toEnvelope_jonesWenzlObj (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    quantumDim ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj n h)) =
      qInt R δ (n + 1) • 𝟙 (𝟙_ (Karoubi (Mat_ (TLCat R δ)))) := by
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.quantumDim_f, Karoubi.smul_f, Karoubi.id_f, Karoubi.tensorUnit_p]
  apply Mat_.hom_ext
  intro u v
  rw [Mat_.trace_apply, Mat_.smul_apply]
  -- The idempotent of the object is the one-term matrix with the entry `f_n`.
  refine Eq.trans (Fintype.sum_eq_single PUnit.unit fun k hk ↦ (hk rfl).elim) ?_
  refine ((congrArg trace (jonesWenzlObj_p h)).trans (trace_jonesWenzlHom h)).trans ?_
  exact congrArg (fun g : 𝟙_ (TLCat R δ) ⟶ 𝟙_ (TLCat R δ) ↦ qInt R δ (n + 1) • g)
    (Mat_.id_apply_self (𝟙_ (Mat_ (TLCat R δ))) u).symm

/-- **The last Jones–Wenzl object has dimension zero**: if `[1], …, [n]` are units and
`[n + 1] = 0`, then the image of `X_n` in the envelope has quantum dimension zero. -/
theorem quantumDim_toEnvelope_jonesWenzlObj_eq_zero
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (hn : qInt R δ (n + 1) = 0) :
    quantumDim ((Karoubi.toEnvelope (TLCat R δ)).obj (jonesWenzlObj n h)) = 0 := by
  rw [quantumDim_toEnvelope_jonesWenzlObj, hn, zero_smul]

/-- The quantum dimension of the Jones–Wenzl object `X_n` of the envelope is `[n + 1]`, when `[k]`
is a unit for every `k > 0`. -/
theorem quantumDim_genericJonesWenzl (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) (n : ℕ) :
    quantumDim (genericJonesWenzl h n) =
      qInt R δ (n + 1) • 𝟙 (𝟙_ (Karoubi (Mat_ (TLCat R δ)))) :=
  quantumDim_toEnvelope_jonesWenzlObj _

end TauCeti.TLCat
