/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.LocalConditions
public import TauCeti.FieldTheory.Hilbertian.SeveralParameters.Basic

/-!
# Hilbert irreducibility in several parameters over number fields, with local conditions

Let `K` be a number field and `σ` any set of parameters. For a finite family of polynomials
`f ∈ K[T_σ][Y]` irreducible over the field `K(T_σ)`, the points `t ∈ K^σ` at which every `f(t, Y)`
is irreducible of the same degree as `f` are Zariski dense, and they are dense in `∏_{w ∈ S} K_w^σ`
for every finite set `S` of places of `K`, where `K_w` is the completion of `K` at `w`. The two
conditions can be imposed together: every product of nonempty open subsets of the `K_w^σ`, for
`w ∈ S`, contains the image of such a point `t` with `g(t) ≠ 0`, for any nonzero `g ∈ K[T_σ]`.

The open subsets of `K_w^σ` are not assumed to be products over `σ`. After shrinking them to boxes
the statement follows from the one-parameter theorem with local conditions
(`TauCeti.exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem`) applied to one
coordinate at a time.

## Main results

* `TauCeti.hilbert_irreducibility`: Hilbert's irreducibility theorem over a number field, for
  several parameters and with a polynomial guard.
* `TauCeti.exists_eval_ne_zero_forall_irreducible_map_eval_forall_algebraMap_mem`: the same with
  open conditions at finitely many places.
* `TauCeti.exists_eval_ne_zero_forall_irreducible_map_eval_forall_apply_sub_lt`: the same with the
  coordinates close to prescribed targets at finitely many places.
* `TauCeti.dense_image_setOf_eval_ne_zero_and_forall_irreducible_map_eval`: density in the product
  of the affine spaces over the completions.

## References

* J.-P. Serre, *Topics in Galois Theory*, §§3.2, 3.4 and 3.5.
* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §13.3 and Chapter 13 notes.
-/

public section

open Polynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K] [NumberField K] {σ : Type*}

/-- **Hilbert's irreducibility theorem** over a number field `K`, for any set `σ` of
parameters. For every finite family `s` of polynomials in `K[T_σ][Y]` irreducible over the field
`K(T_σ)` and every nonzero `g ∈ K[T_σ]` there is a point `t ∈ K^σ` with `g(t) ≠ 0` at which every
`f(t, Y)`, for `f ∈ s`, is irreducible of the same degree as `f`. -/
theorem hilbert_irreducibility {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      ∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t)) :=
  (isHilbertian_of_numberField K).exists_eval_ne_zero_forall_irreducible_map_eval hs hg

/-- **Hilbert irreducibility in several parameters with open local conditions.** Let `K` be a number
field, `S` a finite set of places of `K`, and `W w` a nonempty open subset of `K_w^σ` for each
`w ∈ S`, where `K_w` is the completion. For every finite family `s` of polynomials in `K[T_σ][Y]`
irreducible over the field `K(T_σ)` and every nonzero `g ∈ K[T_σ]` there is a point `t ∈ K^σ` with
`g(t) ≠ 0`, whose image in `K_w^σ` lies in `W w` for every `w ∈ S`, at which every `f(t, Y)`, for
`f ∈ s`, is irreducible of the same degree as `f`. -/
theorem exists_eval_ne_zero_forall_irreducible_map_eval_forall_algebraMap_mem
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) (S : Finset (AbsoluteValue.Place K))
    {W : (w : AbsoluteValue.Place K) → Set (σ → w.val.Completion)} (hW : ∀ w ∈ S, IsOpen (W w))
    (hWne : ∀ w ∈ S, (W w).Nonempty) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      (∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t))) ∧
      ∀ w ∈ S, (fun i ↦ algebraMap K w.val.Completion (t i)) ∈ W w := by
  -- Shrink each `W w` to a box `∏ U w i` of nonempty open sets.
  have hbox (w : AbsoluteValue.Place K) : ∃ U : σ → Set w.val.Completion,
      w ∈ S → (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧ Set.univ.pi U ⊆ W w := by
    by_cases hw : w ∈ S
    · obtain ⟨x, hx⟩ := hWne w hw
      classical
      obtain ⟨I, u, hu, huW⟩ := isOpen_pi_iff.mp (hW w hw) x hx
      refine ⟨fun i ↦ if i ∈ I then u i else Set.univ, fun _ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
      · by_cases hi : i ∈ I
        · simp only [ite_eq_left hi]
          exact ⟨(hu i hi).1, x i, (hu i hi).2⟩
        · simp [hi]
      · intro y hy
        exact huW fun i hi ↦ by simpa only [ite_eq_left (Finset.mem_coe.mp hi)] using hy i trivial
    · exact ⟨fun _ ↦ Set.univ, fun h ↦ (hw h).elim⟩
  choose U hU using hbox
  obtain ⟨t, htD, hgt, hst⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval
    (D := fun i ↦ {x | ∀ w ∈ S, algebraMap K w.val.Completion x ∈ U w i}) (fun i s' hs' ↦ by
      obtain ⟨x, -, -, hx, hxS⟩ := exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem
        hs' one_ne_zero Set.finite_empty S (fun w hw ↦ ((hU w hw).1 i).1)
        fun w hw ↦ ((hU w hw).1 i).2
      exact ⟨x, hx, hxS⟩) hs hg
  exact ⟨t, hgt, hst, fun w hw ↦ (hU w hw).2 fun i _ ↦ htD i w hw⟩

/-- **Hilbert irreducibility in several parameters with local conditions.** Let `K` be a number
field, `S` a finite set of places of `K`, `z w ∈ K^σ` targets and `ε > 0`. For every finite family
`s` of polynomials in `K[T_σ][Y]` irreducible over the field `K(T_σ)` and every nonzero `g ∈ K[T_σ]`
there is a point `t ∈ K^σ` with `g(t) ≠ 0` and `w (t i - z w i) < ε` for all `w ∈ S` and `i ∈ σ`, at
which every `f(t, Y)`, for `f ∈ s`, is irreducible of the same degree as `f`. -/
theorem exists_eval_ne_zero_forall_irreducible_map_eval_forall_apply_sub_lt
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) (S : Finset (AbsoluteValue.Place K))
    (z : AbsoluteValue.Place K → σ → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      (∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t))) ∧
      ∀ w ∈ S, ∀ i, w (t i - z w i) < ε := by
  obtain ⟨t, htD, hgt, hst⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval
    (D := fun i ↦ {x | ∀ w ∈ S, w (x - z w i) < ε}) (fun i _ hs' ↦
      exists_mem_hilbertSet_forall_apply_sub_lt hs' S (fun w ↦ z w i) hε) hs hg
  exact ⟨t, hgt, hst, fun w hw i ↦ htD i w hw⟩

/-- **Density at finitely many places.** Let `K` be a number field, `s` a finite family of
polynomials in `K[T_σ][Y]` irreducible over the field `K(T_σ)`, and `g ∈ K[T_σ]` nonzero. The points
`t ∈ K^σ` with `g(t) ≠ 0` at which every `f(t, Y)`, for `f ∈ s`, is irreducible of the same degree
as `f` are dense in `∏_{w ∈ S} K_w^σ` for every finite set `S` of places, where `K_w` is the
completion of `K` at `w`. -/
theorem dense_image_setOf_eval_ne_zero_and_forall_irreducible_map_eval
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) (S : Finset (AbsoluteValue.Place K)) :
    Dense ((fun (t : σ → K) (w : S) (i : σ) ↦
        algebraMap K (w : AbsoluteValue.Place K).val.Completion (t i)) ''
      {t | MvPolynomial.eval t g ≠ 0 ∧ ∀ f ∈ s,
        (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
          Irreducible (f.map (MvPolynomial.eval t))}) := by
  classical
  refine dense_iff_inter_open.mpr fun V hV ⟨x, hx⟩ ↦ ?_
  obtain ⟨U, hU, hUV⟩ := isOpen_pi_iff'.mp hV x hx
  obtain ⟨t, hgt, hst, htS⟩ :=
    exists_eval_ne_zero_forall_irreducible_map_eval_forall_algebraMap_mem hs hg S
      (W := fun w ↦ if h : w ∈ S then U ⟨w, h⟩ else Set.univ)
      (fun w hw ↦ by simpa [hw] using (hU ⟨w, hw⟩).1)
      fun w hw ↦ by simpa [hw] using ⟨_, (hU ⟨w, hw⟩).2⟩
  exact ⟨_, hUV fun w _ ↦ by simpa using htS w w.property, t, ⟨hgt, hst⟩, rfl⟩

end TauCeti
