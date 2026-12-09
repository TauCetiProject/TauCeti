/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.Algebra.TemperleyLieb.MarkovTrace

/-!
# The diagrammatic Markov trace and the conditional expectation

For a commutative ring `R` and a loop value `δ : R`, closing the last strand of a diagram on
`n + 1` strands to the right gives a diagram on `n` strands: this is the **conditional expectation**
`TauCeti.TLAlg.condExp R δ n : TLAlg R δ (n + 1) →ₗ[R] TLAlg R δ n`, the composite
`x ↦ (𝟙 ⊗ cup) ≫ (x ⊗ 𝟙) ≫ (𝟙 ⊗ cap)` in the linear Temperley–Lieb category. Closing every strand
in this way, from the right, gives the **diagrammatic Markov trace**
`TauCeti.TLAlg.trace R δ n : TLAlg R δ n →ₗ[R] R`: a diagram with `c` closed circles after closing
all its strands is sent to `δ ^ c`. The trace is unnormalized, `trace 1 = δ ^ n`.

The expectation is a bimodule map over the algebra on `n` strands included by
`TauCeti.TLAlg.incl`: `condExp (incl a * x * incl b) = a * condExp x * b`. It multiplies the
image of the tower inclusion by `δ` and sends the last generator to `1`. The trace on `n + 1`
strands is the trace on `n` strands of the expectation, so the trace satisfies the compatibility
`trace (incl x) = δ * trace x` and the **Markov property** `trace (incl x * e_last) = trace x`.

Traciality is not visible from the closure formula. It comes from the tower normal form of the
presented algebra: by induction on the number of strands, the closure agrees through
`TauCeti.TemperleyLieb.toTLAlg` with the Markov trace of the presented tower given by
`TauCeti.TemperleyLieb.exists_isMarkovTrace`, which is tracial. Hence the diagrammatic trace,
pulled back along `toTLAlg`, is a Markov trace on the presented algebras
(`TauCeti.TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg`). At `δ = -(q + q⁻¹)` it is the
spin-model trace `TauCeti.TemperleyLieb.markovTrace`, and on the diagram algebras it is the only
family of linear forms with these properties (`TauCeti.TLAlg.eq_trace`).

## Main definitions

* `TauCeti.TLAlg.condExp`: the conditional expectation closing the last strand.
* `TauCeti.TLAlg.trace`: the diagrammatic Markov trace closing all strands.

## Main results

* `TauCeti.TLAlg.condExp_incl_mul_mul_incl`: the expectation is a bimodule map.
* `TauCeti.TLAlg.condExp_incl`, `TauCeti.TLAlg.condExp_e_last`: the expectation of an included
  element and of the last generator.
* `TauCeti.TLAlg.trace_one`, `TauCeti.TLAlg.trace_incl`, `TauCeti.TLAlg.trace_incl_mul_e_last`,
  `TauCeti.TLAlg.trace_mul_comm`: the axioms of an unnormalized Markov trace.
* `TauCeti.TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg`: the diagrammatic trace is a Markov
  trace on the presented algebras.
* `TauCeti.TemperleyLieb.trace_toTLAlg_eq_markovTrace`: comparison with the spin-model trace.
* `TauCeti.TLAlg.eq_trace`: uniqueness of the diagrammatic trace.

## References

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), 1–25, §§3–4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §2.8.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Definition 2.1.7
  and Lemma 5.1.5.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

/-! ### Moving one strand between whiskerings

In `TLCat R δ` the tensor product adds the numbers of points and the associators are identities,
so the identities below are the usual coherence statements with the associators removed. They
serve the computation of the expectation of the last generator. -/

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- Whiskering the cup by `n + 1` strands is whiskering it by one strand, then by `n`. -/
private theorem whiskerLeft_succ_cup (n : ℕ) :
    (of (n + 1) : TLCat R δ) ◁ cup = of n ◁ (of 1 ◁ cup) := by
  have h := tensor_whiskerLeft (of n : TLCat R δ) (of 1) cup
  simp only [associator_inv, associator_hom, eqToHom_refl] at h
  -- The associators became identities typed by objects equal to their neighbours by unfolding.
  erw [Category.id_comp, Category.comp_id] at h
  exact h

/-- Whiskering the cap by `n + 1` strands is whiskering it by one strand, then by `n`. -/
private theorem whiskerLeft_succ_cap (n : ℕ) :
    (of (n + 1) : TLCat R δ) ◁ cap = of n ◁ (of 1 ◁ cap) := by
  have h := tensor_whiskerLeft (of n : TLCat R δ) (of 1) cap
  simp only [associator_inv, associator_hom, eqToHom_refl] at h
  -- The associators became identities typed by objects equal to their neighbours by unfolding.
  erw [Category.id_comp, Category.comp_id] at h
  exact h

/-- Whiskering on the left and on the right commute, for endomorphisms of two strands. -/
private theorem whiskerLeft_whiskerRight_one {n : ℕ} (g : (of 2 : TLCat R δ) ⟶ of 2) :
    (of n ◁ g) ▷ (of 1 : TLCat R δ) = of n ◁ (g ▷ of 1) := by
  have h := whisker_assoc (of n : TLCat R δ) g (of 1)
  simp only [associator_inv, associator_hom, eqToHom_refl] at h
  -- The associators became identities typed by objects equal to their neighbours by unfolding.
  erw [Category.id_comp, Category.comp_id] at h
  exact h

end TLCat

namespace TLAlg

variable (R : Type u) [CommRing R] (δ : R)

/-! ### The conditional expectation -/

/-- The **conditional expectation** `TL_(n+1) → TL_n`: close the last strand of a diagram on
`n + 1` strands to the right, by a cup below and a cap above,
`x ↦ ρ⁻¹ ≫ (𝟙 ⊗ η) ≫ α⁻¹ ≫ (x ⊗ 𝟙) ≫ α ≫ (𝟙 ⊗ ε) ≫ ρ`, where the coevaluation `η` and the
evaluation `ε` of `of 1` are `TLCat.cup` and `TLCat.cap`. A circle closed in the process
evaluates to `δ`. -/
noncomputable def condExp (n : ℕ) : TLAlg R δ (n + 1) →ₗ[R] TLAlg R δ n where
  toFun x := End.of ((ρ_ (TLCat.of n)).inv ≫ TLCat.of n ◁ η_ (TLCat.of 1) (TLCat.of 1) ≫
    (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).inv ≫ x.asHom ▷ TLCat.of 1 ≫
    (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).hom ≫ TLCat.of n ◁ ε_ (TLCat.of 1) (TLCat.of 1) ≫
    (ρ_ (TLCat.of n)).hom)
  map_add' x y := by ext1; simp
  map_smul' r x := by ext1; simp

variable {R δ}

/-- The defining formula of the conditional expectation. -/
theorem asHom_condExp {n : ℕ} (x : TLAlg R δ (n + 1)) :
    (condExp R δ n x).asHom = (ρ_ (TLCat.of n)).inv ≫ TLCat.of n ◁ η_ (TLCat.of 1) (TLCat.of 1) ≫
      (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).inv ≫ x.asHom ▷ TLCat.of 1 ≫
      (α_ (TLCat.of n) (TLCat.of 1) (TLCat.of 1)).hom ≫ TLCat.of n ◁ ε_ (TLCat.of 1) (TLCat.of 1) ≫
      (ρ_ (TLCat.of n)).hom :=
  (rfl)

/-- **The expectation is a bimodule map** over the algebra on `n` strands, included by adding a
strand on the right: `condExp (incl a * x * incl b) = a * condExp x * b`. -/
theorem condExp_incl_mul_mul_incl {n : ℕ} (a b : TLAlg R δ n) (x : TLAlg R δ (n + 1)) :
    condExp R δ n (incl R δ n a * x * incl R δ n b) = a * condExp R δ n x * b := by
  ext1
  simp only [asHom_condExp, End.mul_asHom, asHom_incl, comp_whiskerRight, Category.assoc]
  -- Slide `b` below the cup and `a` above the cap.
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- Closing the added strand of an included element is a closed circle: `condExp (incl a) = δ • a`.
-/
@[simp]
theorem condExp_incl {n : ℕ} (a : TLAlg R δ n) : condExp R δ n (incl R δ n a) = δ • a := by
  ext1
  simp only [asHom_condExp, asHom_incl, End.smul_asHom]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, TLCat.coevaluation_comp_evaluation_one]
  simp

/-- The expectation of the unit is `δ`: closing a straight strand gives one circle. -/
@[simp]
theorem condExp_one (n : ℕ) : condExp R δ n 1 = δ • 1 := by
  rw [← map_one (incl R δ n), condExp_incl]

/-- **The expectation of the last generator is `1`**: closing the last strand of `e_(n+1)` on
`n + 2` strands straightens a zigzag. -/
@[simp]
theorem condExp_e_last (n : ℕ) : condExp R δ (n + 1) (e R δ (Fin.last n)) = 1 := by
  ext1
  rw [asHom_condExp, asHom_e_last, End.one_asHom, TLCat.coevaluation_one, TLCat.evaluation_one]
  simp only [TLCat.associator_hom, TLCat.associator_inv, TLCat.rightUnitor_hom,
    TLCat.rightUnitor_inv, eqToHom_refl]
  -- The structural isomorphisms of `TLCat R δ` are identities typed by objects equal to their
  -- neighbours only by unfolding the tensor product.
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rw [TLCat.whiskerLeft_succ_cup, TLCat.whiskerLeft_whiskerRight_one, TLCat.whiskerLeft_succ_cap,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, TLCat.whiskerLeft_cup_comp_cap_whiskerRight_assoc,
    TLCat.cup_whiskerRight_comp_whiskerLeft_cap]
  -- The two identities are typed by `of 1` and by `of 1 ⊗ of 0`, equal only by unfolding.
  erw [Category.comp_id]
  exact MonoidalCategory.whiskerLeft_id (TLCat.of n : TLCat R δ) (TLCat.of 1)

/-- Closing the last strand of `incl a * e_last * incl b` straightens the zigzag:
`condExp (incl a * e_last * incl b) = a * b`. -/
@[simp]
theorem condExp_incl_mul_e_last_mul_incl {n : ℕ} (a b : TLAlg R δ (n + 1)) :
    condExp R δ (n + 1) (incl R δ (n + 1) a * e R δ (Fin.last n) * incl R δ (n + 1) b) = a * b := by
  rw [condExp_incl_mul_mul_incl, condExp_e_last, mul_one]

/-- Closing the last strand of `incl a * e_last` gives `a`. -/
@[simp]
theorem condExp_incl_mul_e_last {n : ℕ} (a : TLAlg R δ (n + 1)) :
    condExp R δ (n + 1) (incl R δ (n + 1) a * e R δ (Fin.last n)) = a := by
  simpa using condExp_incl_mul_e_last_mul_incl a 1

/-! ### The diagrammatic Markov trace -/

variable (R δ) in
/-- The **diagrammatic Markov trace** `TL_n → R`: close every strand to the right, one at a time
from the last one, and read off the resulting multiple of the empty diagram. So a diagram is sent
to `δ ^ c`, where `c` is the number of circles of its closure; the trace is unnormalized,
`trace 1 = δ ^ n`. -/
noncomputable def trace : ∀ n : ℕ, TLAlg R δ n →ₗ[R] R
  | 0 => TLCat.endZeroAlgEquiv.toLinearMap
  | n + 1 => trace n ∘ₗ condExp R δ n

/-- On no strands, the trace is the identification of `End (of 0)` with `R`. -/
theorem trace_zero (x : TLAlg R δ 0) : trace R δ 0 x = TLCat.endZeroAlgEquiv x :=
  (rfl)

/-- **The trace factors through the expectation**: closing the last strand and then the others
is closing all strands. -/
@[simp]
theorem trace_condExp {n : ℕ} (x : TLAlg R δ (n + 1)) :
    trace R δ n (condExp R δ n x) = trace R δ (n + 1) x :=
  (rfl)

/-- **Compatibility with the tower**: adding a strand multiplies the trace by `δ`. -/
@[simp]
theorem trace_incl {n : ℕ} (x : TLAlg R δ n) :
    trace R δ (n + 1) (incl R δ n x) = δ * trace R δ n x := by
  rw [← trace_condExp, condExp_incl, map_smul, smul_eq_mul]

/-- The trace of the identity on `n` strands is `δ ^ n`, the value of `n` nested circles. -/
@[simp]
theorem trace_one (n : ℕ) : trace R δ n 1 = δ ^ n := by
  induction n with
  | zero => simp [trace_zero]
  | succ n ih => rw [← map_one (incl R δ n), trace_incl, ih, pow_succ', mul_comm]

/-- **The Markov property**: closing `incl x * e_last` on `n + 2` strands is closing `x` on `n + 1`
strands. -/
@[simp]
theorem trace_incl_mul_e_last {n : ℕ} (x : TLAlg R δ (n + 1)) :
    trace R δ (n + 2) (incl R δ (n + 1) x * e R δ (Fin.last n)) = trace R δ (n + 1) x := by
  rw [← trace_condExp, condExp_incl_mul_e_last]

end TLAlg

namespace TemperleyLieb

variable {R : Type u} [CommRing R] {δ : R}

/-- The diagrammatic trace agrees, through `toTLAlg`, with every Markov trace on the presented
algebras. The proof is by induction on the number of strands, along the tower normal form. -/
private theorem trace_toTLAlg_eq_of_isMarkovTrace {τ : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (hτ : IsMarkovTrace R δ τ) : ∀ (n : ℕ) (x : TemperleyLieb R δ n),
      TLAlg.trace R δ n (toTLAlg R δ n x) = τ n x
  | 0, x | 1, x => by
    -- On at most one strand every element is a scalar.
    rw [eq_algebraMap_aug_of_le_one (by decide) x, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      TLAlg.trace_one, hτ.map_one]
  | n + 2, x => by
    have hspan := span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top (R := R) (δ := δ) n
    have hx : x ∈ Submodule.span R _ := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · rw [toTLAlg_strandIncl, TLAlg.trace_incl, trace_toTLAlg_eq_of_isMarkovTrace hτ (n + 1),
          hτ.map_strandIncl]
      · rw [map_mul (toTLAlg R δ (n + 2)), map_mul (toTLAlg R δ (n + 2)), toTLAlg_strandIncl,
          toTLAlg_strandIncl, toTLAlg_e, ← TLAlg.trace_condExp,
          TLAlg.condExp_incl_mul_e_last_mul_incl, ← map_mul (toTLAlg R δ (n + 1)),
          trace_toTLAlg_eq_of_isMarkovTrace hτ (n + 1), hτ.map_strandIncl_mul_e_last_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add]
    | smul r y _ hy => rw [map_smul, map_smul, hy, map_smul]

/-- **The diagrammatic trace is a Markov trace** on the presented Temperley–Lieb algebras: closing
all strands of the image under `toTLAlg` is tracial, compatible with the strand inclusions, has the
Markov property and sends `1` to `δ ^ n`. -/
theorem isMarkovTrace_trace_comp_toTLAlg :
    IsMarkovTrace R δ fun n ↦ (TLAlg.trace R δ n).comp (toTLAlg R δ n).toLinearMap := by
  obtain ⟨τ, hτ⟩ := exists_isMarkovTrace R δ
  convert hτ using 1
  ext n x
  exact trace_toTLAlg_eq_of_isMarkovTrace hτ n x

/-- At `δ = -(q + q⁻¹)` for a unit `q`, the diagrammatic trace is the spin-model trace
`TauCeti.TemperleyLieb.markovTrace`. -/
theorem trace_toTLAlg_eq_markovTrace (q : Rˣ) (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) : TLAlg.trace R δ n (toTLAlg R δ n x) = markovTrace q hδ x :=
  trace_toTLAlg_eq_of_isMarkovTrace (isMarkovTrace_markovTrace q hδ) n x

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
  have h_one : ∀ n, tr n 1 = δ ^ n := fun n ↦ by
    induction n with
    | zero => rw [h_zero, pow_zero]
    | succ n ih => rw [← map_one (incl R δ n), h_incl, ih, pow_succ', mul_comm]
  have hτ : TemperleyLieb.IsMarkovTrace R δ
      fun n ↦ (tr n).comp (TemperleyLieb.toTLAlg R δ n).toLinearMap :=
    ⟨fun n ↦ by simp [h_one],
      fun n x y ↦ by simp [h_mul_comm n (TemperleyLieb.toTLAlg R δ n x)],
      fun n x ↦ by simp [h_incl],
      fun n x ↦ by simp [h_markov]⟩
  ext n x : 2
  obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n x
  exact LinearMap.congr_fun
    (congrFun (hτ.unique TemperleyLieb.isMarkovTrace_trace_comp_toTLAlg) n) a

end TLAlg

end TauCeti
