/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.Hilbertian.Basic
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.MvPolynomial.IrreducibleSpecialization
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Hilbert irreducibility in several parameters

Let `K` be a Hilbertian field of characteristic zero and let `σ` be a set of parameters. For
every finite family of polynomials `f ∈ K[T_σ][Y]` irreducible over the field `K(T_σ)` there are
points `t ∈ K^σ` at which every `f(t, Y) ∈ K[Y]` is irreducible of the same degree as `f`, and these
points are Zariski dense: a nonzero polynomial guard `g(t) ≠ 0` can be imposed.

The theorem is proved in a form that also controls where the coordinates of `t` lie: if for every
`i ∈ σ` a set `D i ⊆ K` meets the Hilbert set of every finite family of irreducible polynomials in
`K(T)[Y]`, then `t` can be found in `∏ D i`. With `D i = K` this is the statement for Hilbertian
fields. For a number field `K`, with `D i` the set of `x ∈ K` that lie in a prescribed nonempty open
subset of `K_w`, for instance a ball, for each of finitely many places `w`, it gives Hilbert
specialization with local conditions.

## Proof

Only finitely many parameters occur in the polynomials. Restrict to those parameters and
choose allowed values for the rest. Specialize the remaining parameters one at a time.
For the first one, `T₀`, a polynomial irreducible over
the fraction field of `K[T₀][T₁, …, T_r]` stays irreducible over that of `K[T₁, …, T_r]` as soon as
finitely many irreducible polynomials in `K[T₀][X]` stay irreducible and a nonzero polynomial in
`T₀` does not vanish (`Polynomial.exists_forall_irreducible_map_map_algebraMap`, a consequence of
the Kronecker substitution). This is a condition of Hilbert type in one parameter.

## Main results

* `TauCeti.exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval`: the theorem with the
  coordinates in prescribed sets that meet every one-parameter Hilbert set.
* `TauCeti.IsHilbertian.exists_eval_ne_zero_forall_irreducible_map_eval`: Hilbert irreducibility in
  several parameters over a Hilbertian field of characteristic zero.

## References

* J.-P. Serre, *Topics in Galois Theory*, §§3.1 and 3.2.
* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §§12.1 and 13.4.
-/

public section

open Polynomial

namespace TauCeti

open RationalSpecialization

variable {K : Type*} [Field K]

/-- The one-parameter step for polynomials in `K[T][Y]`: a set `D` meeting all Hilbert sets contains
a point at which a finite family of irreducible polynomials of positive degree stays irreducible and
a nonzero polynomial `a ∈ K[T]` does not vanish. -/
private theorem exists_mem_eval_ne_zero_forall_irreducible_map_evalRingHom {D : Set K}
    (hD : ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D).Nonempty)
    {s : Finset K[X][X]} (hs : ∀ q ∈ s, Irreducible q ∧ 0 < q.natDegree) {a : K[X]} (ha : a ≠ 0) :
    ∃ t ∈ D, a.eval t ≠ 0 ∧ ∀ q ∈ s, Irreducible (q.map (evalRingHom t)) := by
  classical
  obtain ⟨p, hp, -, hpa⟩ :=
    exists_hilbertSet_singleton_eq_setOf_notMem_and_eval_ne_zero ha Set.finite_empty
  obtain ⟨t, ht, htD⟩ := hD (insert p (s.image (map (algebraMap K[X] (RatFunc K))))) (by
    simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, hp, true_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun q hq ↦ (((hs q hq).1.isPrimitive
      (hs q hq).2.ne').irreducible_iff_irreducible_map_fraction_map).mp (hs q hq).1)
  rw [Finset.coe_insert, hilbertSet_insert, hpa] at ht
  refine ⟨t, htD, ht.1.2, fun q hq ↦ ?_⟩
  rw [← specialize_map_algebraMap]
  exact (mem_hilbertSet.mp ht.2 _ (by simpa using ⟨q, hq, rfl⟩)).2.2

/-- Specializing the parameter `none` in a set `D` meeting all Hilbert sets: some `t ∈ D` and a ring
homomorphism `ψ` that evaluates this parameter at `t` keep a finite family irreducible over the
field of rational functions, and a given polynomial nonzero. -/
private theorem exists_mem_forall_irreducible_map_option {τ : Type*} {D : Set K}
    (hD : ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D).Nonempty)
    {s : Finset (MvPolynomial (Option τ) K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial (Option τ) K)))))
    {g : MvPolynomial (Option τ) K} (hg : g ≠ 0) :
    ∃ t ∈ D, ∃ ψ : MvPolynomial (Option τ) K →+* MvPolynomial τ K,
      (∀ u, (MvPolynomial.eval u).comp ψ = MvPolynomial.eval fun i ↦ i.elim t u) ∧ ψ g ≠ 0 ∧
      ∀ f ∈ s, Irreducible ((f.map ψ).map (algebraMap _ (FractionRing (MvPolynomial τ K)))) := by
  classical
  let θ : MvPolynomial (Option τ) K ≃+* MvPolynomial τ K[X] :=
    (MvPolynomial.optionEquivRight K τ).toRingEquiv
  have hstep (f : s) := exists_forall_irreducible_map_map_algebraMap (k := K)
    (E := FractionRing (MvPolynomial τ K[X])) (L := FractionRing (MvPolynomial τ K))
    ((irreducible_map_map_ringEquiv_iff (K := FractionRing (MvPolynomial (Option τ) K)) θ).mpr
      (hs f f.property))
  choose S a ha hS hirr using hstep
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp ((map_ne_zero_iff θ θ.injective).mpr hg)
  obtain ⟨t, htD, ht, htS⟩ := exists_mem_eval_ne_zero_forall_irreducible_map_evalRingHom hD
    (s := Finset.univ.biUnion S) (by simpa using fun q f hf hq ↦ hS ⟨f, hf⟩ q hq)
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun f (_ : f ∈ Finset.univ) ↦ ha f) hμ)
  rw [eval_mul, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ht
  refine ⟨t, htD, (MvPolynomial.map (evalRingHom t)).comp θ, fun u ↦ ?_, fun h ↦ ht.2 ?_,
    fun f hf ↦ ?_⟩
  · ext x
    · simp [θ]
    · cases x <;> simp [θ]
  · have := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) μ
    simpa [MvPolynomial.coeff_map] using this
  · rw [← Polynomial.map_map]
    exact hirr ⟨f, hf⟩ _ (ht.1 _ (Finset.mem_univ _)) fun q hq ↦
      htS q (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hq⟩)

/-- `exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval` without the statement on degrees,
by induction on the number of parameters. -/
private theorem exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval_aux {σ : Type*}
    [Finite σ] {D : σ → Set K}
    (hD : ∀ i, ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D i).Nonempty)
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, (∀ i, t i ∈ D i) ∧ MvPolynomial.eval t g ≠ 0 ∧
      ∀ f ∈ s, Irreducible (f.map (MvPolynomial.eval t)) := by
  classical
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨t, htD, hgt, hst⟩ := ih (D := fun i ↦ D (e i)) (fun i ↦ hD (e i))
      (s := s.image (map ((MvPolynomial.renameEquiv K e.symm).toRingEquiv : _ →+* _)))
      (by
        simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun f hf ↦ (irreducible_map_map_ringEquiv_iff _).mpr (hs f hf))
      (g := MvPolynomial.rename e.symm g)
      ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ e.symm.injective)).mpr hg)
    refine ⟨t ∘ e.symm, fun i ↦ by simpa using htD (e.symm i), by
      rwa [← MvPolynomial.eval_rename], fun f hf ↦ ?_⟩
    have := hst _ (Finset.mem_image_of_mem _ hf)
    rw [Polynomial.map_map] at this
    convert this using 2
    ext <;> simp
  | h_empty =>
    refine ⟨isEmptyElim, isEmptyElim, ?_, fun f hf ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective _ g
      simpa using hg
    · -- Without parameters, `K` is its own field of rational functions.
      have h := (irreducible_map_map_ringEquiv_iff (L := K)
        (MvPolynomial.isEmptyRingEquiv K PEmpty)).mpr (hs f hf)
      rw [Algebra.algebraMap_self, Polynomial.map_id] at h
      convert h using 2
      ext x
      · simp
      · exact isEmptyElim x
  | h_option ih =>
    obtain ⟨t₀, ht₀, ψ, hψ, hψg, hψs⟩ := exists_mem_forall_irreducible_map_option (hD none) hs hg
    obtain ⟨t, ht, hgt, hst⟩ := ih (D := fun i ↦ D (some i)) (fun i ↦ hD (some i))
      (s := s.image (map ψ)) (by simpa using hψs) hψg
    refine ⟨fun i ↦ i.elim t₀ t, Option.forall.mpr ⟨ht₀, ht⟩, ?_, fun f hf ↦ ?_⟩
    · rwa [← hψ]
    · rw [← hψ, ← Polynomial.map_map]
      exact hst _ (Finset.mem_image_of_mem _ hf)

/-- The prescribed-coordinate theorem for finitely many parameters. -/
private theorem exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval_of_finite
    {σ : Type*} [Finite σ]
    {D : σ → Set K}
    (hD : ∀ i, ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D i).Nonempty)
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, (∀ i, t i ∈ D i) ∧ MvPolynomial.eval t g ≠ 0 ∧
      ∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t)) := by
  have hlc : ∏ f ∈ s, f.leadingCoeff ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf ↦
    leadingCoeff_ne_zero.mpr fun h ↦ (hs f hf).ne_zero (by rw [h, Polynomial.map_zero])
  obtain ⟨t, htD, hgt, hst⟩ :=
    exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval_aux hD hs (mul_ne_zero hg hlc)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hgt
  exact ⟨t, htD, hgt.1, fun f hf ↦
    ⟨natDegree_map_of_leadingCoeff_ne_zero _ (hgt.2 f hf), hst f hf⟩⟩

/-- **Hilbert irreducibility in several parameters, with coordinates in prescribed sets.** Let `σ`
be a set of parameters and suppose that for every `i ∈ σ` the set `D i ⊆ K` meets the Hilbert
set of every finite family of irreducible polynomials in `K(T)[Y]`. Then for every finite family `s`
of polynomials in `K[T_σ][Y]` irreducible over the field `K(T_σ)` and every nonzero `g ∈ K[T_σ]`
there is a point `t` with `t i ∈ D i` for all `i` and `g(t) ≠ 0` such that every specialization
`f(t, Y)`, for `f ∈ s`, is irreducible of the same degree as `f`. -/
theorem exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval {σ : Type*}
    {D : σ → Set K}
    (hD : ∀ i, ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X]) ∩ D i).Nonempty)
    {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, (∀ i, t i ∈ D i) ∧ MvPolynomial.eval t g ≠ 0 ∧
      ∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t)) := by
  classical
  -- Only the finite set `τ` of parameters occurs in `g` and in the members of `s`.
  let τ : Finset σ := g.vars ∪ s.biUnion fun f ↦ f.support.biUnion fun n ↦ (f.coeff n).vars
  let ρ : MvPolynomial τ K →+* MvPolynomial σ K :=
    (MvPolynomial.rename ((↑) : τ → σ)).toRingHom
  have hρ : Function.Injective ρ := MvPolynomial.rename_injective _ Subtype.val_injective
  have hrange {p : MvPolynomial σ K} (hp : p.vars ⊆ τ) : ∃ q, ρ q = p :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range p _ Subtype.val_injective (by simpa using hp)
  obtain ⟨g', hg'⟩ := hrange (p := g) Finset.subset_union_left
  have hlift (f : s) : ∃ q : (MvPolynomial τ K)[X], q.map ρ = f := by
    refine (mem_map_range ρ).2 fun n ↦ ?_
    by_cases hn : (f : (MvPolynomial σ K)[X]).coeff n = 0
    · exact hn ▸ zero_mem _
    · exact hrange <| (Finset.subset_biUnion_of_mem (fun n ↦ (f.val.coeff n).vars)
        (mem_support_iff.2 hn)).trans <| (Finset.subset_biUnion_of_mem (fun f ↦
          f.support.biUnion fun n ↦ (f.coeff n).vars) f.property).trans Finset.subset_union_right
  choose q hq using hlift
  obtain ⟨t, htD, hgt, ht⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval_of_finite
    (D := fun i : τ ↦ D i) (fun i ↦ hD i) (s := Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro f
    let ψ := IsFractionRing.map (K := FractionRing (MvPolynomial τ K))
      (L := FractionRing (MvPolynomial σ K)) hρ
    have hψ : Irreducible (((q f).map (algebraMap _ (FractionRing (MvPolynomial τ K)))).map ψ) := by
      convert hs f f.property using 1
      rw [← hq f, Polynomial.map_map, Polynomial.map_map]
      exact congrArg (map · (q f)) (RingHom.ext
        (TauCeti.IsFractionRing.map_algebraMap (K := FractionRing (MvPolynomial τ K))
          (L := FractionRing (MvPolynomial σ K)) hρ))
    have h0 := (Polynomial.map_ne_zero_iff ψ.injective).1 hψ.ne_zero
    exact ((isPrimitive_iff_ne_zero _).2 h0).irreducible_of_irreducible_map_of_leadingCoeff_ne_zero
      ((map_ne_zero ψ).2 (leadingCoeff_ne_zero.2 h0)) hψ) ((map_ne_zero_iff ρ hρ).1 (hg' ▸ hg))
  have hnonempty (i : σ) : (D i).Nonempty := (hD i ∅ (by simp)).mono Set.inter_subset_right
  choose a ha using hnonempty
  let u := fun i ↦ if h : i ∈ τ then t ⟨i, h⟩ else a i
  have heval : (MvPolynomial.eval u).comp ρ = MvPolynomial.eval t := by
    ext <;> simp [ρ, u]
  refine ⟨u, fun i ↦ ?_, ?_, fun f hf ↦ ?_⟩
  · unfold u
    split
    · exact htD ⟨i, by assumption⟩
    · exact ha i
  · rwa [← hg', ← RingHom.comp_apply, heval]
  · have h := ht _ (Finset.mem_image_of_mem q (Finset.mem_univ ⟨f, hf⟩))
    rwa [← natDegree_map_eq_of_injective hρ, hq, ← heval, ← Polynomial.map_map, hq] at h

/-- **Hilbert irreducibility in several parameters.** Let `K` be a Hilbertian field of
characteristic zero and `σ` a set of parameters. For every finite family `s` of polynomials
in `K[T_σ][Y]` irreducible over the field `K(T_σ)`, the points `t ∈ K^σ` at which every `f(t, Y)`,
for `f ∈ s`, is irreducible of the same degree as `f` are Zariski dense: there is one with
`g(t) ≠ 0` for every nonzero `g ∈ K[T_σ]`. -/
theorem IsHilbertian.exists_eval_ne_zero_forall_irreducible_map_eval [CharZero K]
    (hK : IsHilbertian K) {σ : Type*} {s : Finset (MvPolynomial σ K)[X]}
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ t : σ → K, MvPolynomial.eval t g ≠ 0 ∧
      ∀ f ∈ s, (f.map (MvPolynomial.eval t)).natDegree = f.natDegree ∧
        Irreducible (f.map (MvPolynomial.eval t)) := by
  obtain ⟨t, -, h⟩ := exists_forall_mem_eval_ne_zero_forall_irreducible_map_eval
    (D := fun _ ↦ Set.univ)
    (fun _ s hs ↦ by simpa using isHilbertian_iff_of_charZero.mp hK s hs) hs hg
  exact ⟨t, h⟩

end TauCeti
