/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.Algebra.TemperleyLieb.Category.Trace
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace

/-!
# The diagrammatic trace is the Markov trace of the presented tower

The diagrammatic Markov trace `TauCeti.TLAlg.trace`, which closes every strand of a diagram, is
**tracial**: `trace (x * y) = trace (y * x)` (`TauCeti.TLAlg.trace_mul_comm`), that is, closing is
cyclic on products of diagrams. Its pullback along the comparison map
`TauCeti.TemperleyLieb.toTLAlg` from the presented algebras is a Markov trace on the presented
tower (`TauCeti.TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg`), so the `IsMarkovTrace` API of
the presented algebras applies to it. In particular, for a unit `q` with `δ = -(q + q⁻¹)`, this
pullback is the spin-model trace `TauCeti.TemperleyLieb.markovTrace q hδ`
(`TauCeti.TemperleyLieb.trace_toTLAlg_eq_markovTrace`). On the diagram algebras the diagrammatic
trace is the only family of linear forms that is tracial, normalized on no strands, compatible
with the tower and has the Markov property (`TauCeti.TLAlg.eq_trace`).

## Main results

* `TauCeti.TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg`: the diagrammatic trace is a Markov
  trace on the presented algebras.
* `TauCeti.TemperleyLieb.trace_toTLAlg_eq_markovTrace`: comparison with the spin-model trace.
* `TauCeti.TLAlg.trace_mul_comm`: traciality of the diagrammatic trace.
* `TauCeti.TLAlg.eq_trace`: uniqueness of the diagrammatic trace.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25, §§3–4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.8.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Lemma 5.1.5.
-/

public section

namespace TauCeti

universe u

namespace TemperleyLieb

variable {R : Type u} [CommRing R] {δ : R}

/-- The diagrammatic trace, pulled back along `toTLAlg`, agrees with every Markov trace on the
presented algebras. The argument is that of `TauCeti.TemperleyLieb.IsMarkovTraceUpTo.unique`, with
the expectation identities of `TauCeti.TLAlg.condExp` supplying the reductions on the diagram
side. -/
private theorem trace_comp_toTLAlg_eq_of_isMarkovTrace
    {τ : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (hτ : IsMarkovTrace R δ τ) :
    ∀ n : ℕ, TLAlg.trace R δ n ∘ₗ (toTLAlg R δ n).toLinearMap = τ n
  | 0 | 1 => LinearMap.ext fun x ↦ by
    -- On at most one strand every element is a scalar.
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      eq_algebraMap_aug_of_le_one (by decide) x, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      TLAlg.trace_one, hτ.map_one]
  | n + 2 => by
    -- Both sides are determined by their values on the tower normal form, where they reduce to
    -- `n + 1` strands.
    have ih (x : TemperleyLieb R δ (n + 1)) : TLAlg.trace R δ (n + 1) (toTLAlg R δ (n + 1) x) =
        τ (n + 1) x :=
      LinearMap.congr_fun (trace_comp_toTLAlg_eq_of_isMarkovTrace hτ (n + 1)) x
    refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n) ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · simp [toTLAlg_strandIncl, ih, hτ.map_strandIncl]
    · -- Closing the last strand straightens the zigzag, leaving the product on `n + 1` strands.
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← TLAlg.trace_condExp]
      simp [toTLAlg_strandIncl, toTLAlg_e, ← ih, hτ.map_strandIncl_mul_e_last_mul]

/-- **The diagrammatic trace is a Markov trace** on the presented Temperley–Lieb algebras: closing
all strands of the image under `toTLAlg` is tracial, compatible with the strand inclusions, has the
Markov property and sends `1` to `δ ^ n`. -/
theorem isMarkovTrace_trace_comp_toTLAlg :
    IsMarkovTrace R δ fun n ↦ (TLAlg.trace R δ n).comp (toTLAlg R δ n).toLinearMap := by
  obtain ⟨τ, hτ⟩ := exists_isMarkovTrace R δ
  convert hτ using 1
  exact funext (trace_comp_toTLAlg_eq_of_isMarkovTrace hτ)

/-- Every Markov trace on the presented algebras is the diagrammatic trace of the image under
`toTLAlg`. -/
theorem IsMarkovTrace.trace_toTLAlg {τ : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (hτ : IsMarkovTrace R δ τ) {n : ℕ} (x : TemperleyLieb R δ n) :
    TLAlg.trace R δ n (toTLAlg R δ n x) = τ n x :=
  LinearMap.congr_fun (congrFun (isMarkovTrace_trace_comp_toTLAlg.unique hτ) n) x

/-- For a unit `q` with `δ = -(q + q⁻¹)`, the pullback of the diagrammatic trace along `toTLAlg`
is the spin-model trace `TauCeti.TemperleyLieb.markovTrace q hδ`. -/
theorem trace_toTLAlg_eq_markovTrace (q : Rˣ) (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) : TLAlg.trace R δ n (toTLAlg R δ n x) = markovTrace q hδ x :=
  LinearMap.congr_fun (congrFun (isMarkovTrace_trace_comp_toTLAlg.eq_markovTrace q hδ) n) x

end TemperleyLieb

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R}

/-- **Traciality** of the diagrammatic trace: `trace (x * y) = trace (y * x)`. -/
theorem trace_mul_comm {n : ℕ} (x y : TLAlg R δ n) : trace R δ n (x * y) = trace R δ n (y * x) := by
  obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n x
  obtain ⟨b, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n y
  simpa using TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg.map_mul_comm n a b

/-- **Uniqueness of the diagrammatic trace**: a family of linear forms on the diagram algebras that
is tracial, sends the unit on no strands to `1`, is multiplied by `δ` under the tower inclusion and
has the Markov property is the diagrammatic trace. -/
theorem eq_trace {tr : ∀ n : ℕ, TLAlg R δ n →ₗ[R] R} (h_zero : tr 0 1 = 1)
    (h_mul_comm : ∀ n (x y : TLAlg R δ n), tr n (x * y) = tr n (y * x))
    (h_incl : ∀ n (x : TLAlg R δ n), tr (n + 1) (incl R δ n x) = δ * tr n x)
    (h_markov : ∀ n (x : TLAlg R δ (n + 1)),
      tr (n + 2) (incl R δ (n + 1) x * e R δ (Fin.last n)) = tr (n + 1) x) :
    tr = trace R δ := by
  have hτ : TemperleyLieb.IsMarkovTrace R δ
      fun n ↦ (tr n).comp (TemperleyLieb.toTLAlg R δ n).toLinearMap :=
    ⟨fun n ↦ by simp [map_one_eq_pow h_zero h_incl],
      fun n x y ↦ by simp [h_mul_comm n (TemperleyLieb.toTLAlg R δ n x)],
      fun n x ↦ by simp [h_incl],
      fun n x ↦ by simp [h_markov]⟩
  ext n x : 2
  obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n x
  exact LinearMap.congr_fun
    (congrFun (hτ.unique TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg) n) a

end TLAlg

end TauCeti
