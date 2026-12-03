/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.Antidiagonal
public import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.Integral
public import TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.ModTwo
public import TauCeti.Geometry.Manifold.Morse.Boundary.Opposite
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Duality between the bands of a Morse function and of its negation

Let `f` be a Morse function on a manifold of dimension `n` with finitely many critical points, and
`C` boundary coefficients for `f` (`TauCeti.MorseBoundaryCoeffs`). For an order-connected set `s`
of real numbers, `C.complexOn s` is the Morse complex of the critical points with value in `s`;
for `s = Ioc a b` it is the band complex, the quotient of the Morse complex of the sublevel
`{f ≤ b}` by that of `{f ≤ a}`, the Morse-theoretic counterpart of the pair
`({f ≤ b}, {f ≤ a})`. This file proves its duality with a band of `-f`, the Morse-theoretic form of
Poincaré–Lefschetz duality for such pairs of sublevels.

* **The cochain complex.** For a commutative ring `R`, the cochain complex `C.cochainComplexOn s`
  has in degree `i` the `R`-linear forms on the chains of index `i` with value in `s`, and as
  coboundary the dual map `a ↦ a ∘ ∂` of the boundary. Its cohomology is the Morse cohomology of
  the critical points with value in `s`.
* **Generators of the opposite band.** The function `-f` has the same critical points as `f`, a
  critical point of index `i` for `f` has index `n - i` for `-f`, and its value for `-f` lies in
  the set `t` exactly when its value for `f` lies in `s`, if `t` is the image of `s` under
  `x ↦ -x` (stated as `∀ x, -x ∈ t ↔ x ∈ s`, so that `t` can be the interval it is, such as
  `Ico (-b) (-a)` for `s = Ioc a b`). So for `i + k = n` the generators of index `i` with value in
  `s` for `f` are those of index `k` with value in `t` for `-f`
  (`TauCeti.MorseGenerators.negEquiv`).
* **Cochains of `f` are chains of `-f`.** Reading a cochain `a` of `f` of index `i` as the chain
  of `-f` whose coefficient at `q` is `(-1) ^ ((i + 1).choose 2) * a q`
  (`TauCeti.MorseBoundaryCoeffs.dualToNegChain`) is an isomorphism when `i + k = n`. Suppose that
  boundary coefficients `C'` of `-f` are the transposes of those of `f` up to the sign
  `(-1) ^ ind_f p`: `C'.coeff q p = (-1) ^ ind_f p * C.coeff p q`. This holds for the mod-two
  counts of trajectories of `-X`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBoundaryCoeff_neg`), where the sign is `1`,
  and for the integral counts with the dual orientation data on an oriented manifold
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_dual`). The sign
  `(-1) ^ ((i + 1).choose 2)` changes by `(-1) ^ (i + 1)` from `i` to `i + 1`, which absorbs the
  sign of the transposition, so the coboundary of `f` is carried to the boundary of `-f`
  (`TauCeti.MorseBoundaryCoeffs.dualToNegChain_comp_dualMap_boundaryOn`).
* **Duality.** Hence the cohomology of the cochain complex of `f` with values in `s` in degree `i`
  is isomorphic to the homology of the Morse complex of `-f` with values in `t` in degree `k`, for
  `i + k = n` (`TauCeti.MorseBoundaryCoeffs.cohomologyOnEquivNegHomologyOn`), by
  `CochainComplex.homologyIsoOfAntidiagonal`. For `s = Ioc a b` and `t = Ico (-b) (-a)` it
  identifies the Morse cohomology of the pair `({f ≤ b}, {f ≤ a})` with the Morse homology of the
  pair of superlevels `({f > a}, {f > b})`, read through `-f`.

For a Morse–Smale pseudo-gradient `X` adapted to `f` this applies to the mod-two Morse complexes of
`f` and `-f` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCohomologyOnEquivNegHomologyOn`),
with no orientability assumption, and to the integral Morse complexes with coefficients in `R`,
for the dual orientation data on an oriented manifold
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyOnEquivNegHomologyOn`). As for
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegHomology`, the integral
statement is conditional on the hypothesis that the integral Morse boundary of `f` with
coefficients in `R` squares to zero, which builds the complexes. For `s = univ` these are Poincaré
duality for the whole Morse complex. Identifying them with Poincaré–Lefschetz duality in singular
(co)homology needs the comparison of Morse and singular (co)homology, which is not made here.

## Main declarations

* `TauCeti.MorseGenerators.negEquiv`: the generators of `f` with value in `s` are those of `-f`
  with value in `t`, in complementary indices.

In the namespace `TauCeti.MorseBoundaryCoeffs`:

* `cochainComplexOn`: the Morse cochain complex of the critical points with value in `s`.
* `dualToNegChain`: a cochain of `f` with values in `s` read as a chain of `-f` with values in
  `t`; `bijective_dualToNegChain`: in complementary indices it is an isomorphism.
* `dualToNegChain_comp_dualMap_boundaryOn`: it carries the coboundary of `f` to the boundary of
  `-f`.
* `cohomologyOnEquivNegHomologyOn`, `cohomologyOnEquivNegHomologyOn_homologyπ`: the duality of
  (co)homology, and its value on classes.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseCohomologyOnEquivNegHomologyOn`: mod-two duality for the bands of a Morse–Smale
  pseudo-gradient.
* `signedMorseCohomologyOnEquivNegHomologyOn`: integral duality for the bands of a Morse–Smale
  pseudo-gradient on an oriented manifold.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` is the dual complex,
  and Poincaré duality) and §6.4 (the filtration by critical values).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}

/-! ### Generators of the opposite band -/

namespace MorseGenerators

variable {s t : Set ℝ} {i k : ℕ}

/-- **Generators of the opposite band.** Let `f` be a Morse function and `t` the image of `s` under
`x ↦ -x`. For `i + k = dim M`, the critical points of `-f` of index `k` with value in `t` are the
critical points of `f` of index `i` with value in `s`. -/
def negEquiv (hf : IsMorse 𝓘(ℝ, E) f) (hst : ∀ x, -x ∈ t ↔ x ∈ s) (hik : i + k = finrank ℝ E) :
    MorseGenerators E (-f) k t ≃ MorseGenerators E f i s where
  toFun q := ⟨Set.equivOfEq criticalPoints_neg q.val, by
      have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (by simpa using q.val.property)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
      have := q.property.1
      simp only [Set.equivOfEq_apply]
      omega,
    (hst (f q.val.val)).1 q.property.2⟩
  invFun p := ⟨(Set.equivOfEq criticalPoints_neg).symm p.val, by
      have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        p.val.property).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
      have := p.property.1
      simp only [Set.equivOfEq_symm_apply]
      omega,
    (hst (f p.val.val)).2 p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `TauCeti.MorseGenerators.negEquiv` does not move the underlying point. -/
@[simp]
theorem coe_negEquiv_apply (hf : IsMorse 𝓘(ℝ, E) f) (hst : ∀ x, -x ∈ t ↔ x ∈ s)
    (hik : i + k = finrank ℝ E) (q : MorseGenerators E (-f) k t) :
    ((negEquiv hf hst hik q).val : M) = q.val :=
  (rfl)

/-- The inverse of `TauCeti.MorseGenerators.negEquiv` does not move the underlying point. -/
@[simp]
theorem coe_negEquiv_symm_apply (hf : IsMorse 𝓘(ℝ, E) f) (hst : ∀ x, -x ∈ t ↔ x ∈ s)
    (hik : i + k = finrank ℝ E) (p : MorseGenerators E f i s) :
    (((negEquiv hf hst hik).symm p).val : M) = p.val :=
  (rfl)

end MorseGenerators

namespace MorseBoundaryCoeffs

variable {R : Type*} [CommRing R] (C : MorseBoundaryCoeffs E f R)

/-! ### The Morse cochain complex with critical values in a set -/

/-- **The Morse cochain complex with critical values in `s`.** For an order-connected set `s`, the
cochain complex of `R`-modules whose term in degree `n` is the space of `R`-linear forms on the
Morse chains of index `n` with value in `s`, with the coboundary `a ↦ a ∘ ∂` given by the dual map
of the Morse boundary. Its cohomology is the Morse cohomology of the critical points with value in
`s`; for `s = Ioc a b`, that of the band between the sublevels `{f ≤ a}` and `{f ≤ b}`. -/
-- The cochains are `Module.Dual R` of the chains rather than the
-- `HomologicalComplex.linearYonedaObj` of `complexOn s` into `ModuleCat.of R R`, which would need
-- a `ULift` of `R` to live in the universe of the chains. The body is exposed so that the terms of
-- the complex compute to the spaces of linear forms, which the statements of `cochainComplexOn_X`
-- and `cochainComplexOn_d_apply` need.
@[expose]
def cochainComplexOn (s : Set ℝ) [s.OrdConnected] : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (Dual R (MorseGenerators E f n s →₀ R)))
    (fun n ↦ ModuleCat.ofHom (C.boundaryOn s n).dualMap) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, LinearMap.dualMap_comp_dualMap, C.boundaryOn_comp_boundaryOn]
      ext
      simp

section OrdConnected

variable (s : Set ℝ) [s.OrdConnected]

/-- The term of the Morse cochain complex with values in `s` in degree `n` is the space of linear
forms on the Morse chains of index `n` with value in `s`. -/
@[simp]
theorem cochainComplexOn_X (n : ℕ) :
    (C.cochainComplexOn s).X n = ModuleCat.of R (Dual R (MorseGenerators E f n s →₀ R)) :=
  (rfl)

/-- The coboundary of the Morse cochain complex with values in `s` from degree `n` to degree
`n + 1` is the dual map of the Morse boundary with values in `s`. -/
theorem cochainComplexOn_d (n : ℕ) :
    (C.cochainComplexOn s).d n (n + 1) = ModuleCat.ofHom (C.boundaryOn s n).dualMap := by
  simp [cochainComplexOn]

/-- The coboundary of a cochain `a` with values in `s` is `a ∘ ∂`. -/
@[simp]
theorem cochainComplexOn_d_apply (n : ℕ) (a : Dual R (MorseGenerators E f n s →₀ R)) :
    (C.cochainComplexOn s).d n (n + 1) a = a ∘ₗ C.boundaryOn s n := by
  rw [cochainComplexOn_d]
  -- The morphism `ModuleCat.ofHom g` applied to a cochain is `g` applied to it, by definition.
  rfl

/-- There are no cochains with value in `s` above the dimension: every Morse index is at most the
dimension of the model space. -/
theorem isZero_cochainComplexOn_X_of_finrank_lt {n : ℕ} (hn : finrank ℝ E < n) :
    IsZero ((C.cochainComplexOn s).X n) := by
  rw [cochainComplexOn_X, ModuleCat.isZero_iff_subsingleton]
  have : IsEmpty (MorseGenerators E f n s) :=
    ⟨fun p ↦ (manifoldMorseIndex_le_finrank.trans_lt hn).ne p.property.1⟩
  exact ⟨fun a b ↦ LinearMap.ext fun c ↦ by rw [Subsingleton.elim c 0, map_zero, map_zero]⟩

end OrdConnected

/-! ### Cochains of `f` as chains of `-f` -/

variable {s t : Set ℝ}

/-- **A cochain of `f` read as a chain of `-f`.** Let `t` be the image of `s` under `x ↦ -x`. The
coefficient at a critical point `q` of index `k` for `-f` with value in `t` of the chain associated
with a linear form `a` on the chains of `f` of index `i` with value in `s` is
`(-1) ^ ((i + 1).choose 2) * a q` when `q` has index `i` for `f`, and `0` otherwise. For a Morse
function, when `i + k = n` every such `q` has index `i` for `f`, and this is an isomorphism
(`TauCeti.MorseBoundaryCoeffs.bijective_dualToNegChain`); otherwise it is zero
(`TauCeti.MorseBoundaryCoeffs.dualToNegChain_eq_zero`). The sign makes it carry the coboundary of
`f` to the boundary of `-f` (`TauCeti.MorseBoundaryCoeffs.dualToNegChain_comp_dualMap_boundaryOn`).
-/
def dualToNegChain (hst : ∀ x, -x ∈ t ↔ x ∈ s) (i k : ℕ) :
    Dual R (MorseGenerators E f i s →₀ R) →ₗ[R] (MorseGenerators E (-f) k t →₀ R) :=
  haveI : Finite (criticalPoints 𝓘(ℝ, E) (-f)) := by
    rw [criticalPoints_neg]
    exact C.finite_criticalPoints.to_subtype
  { toFun a := Finsupp.equivFunOnFinite.symm fun q ↦
      if hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i then
        (-1) ^ (i + 1).choose 2 *
          a (Finsupp.single ⟨⟨q.val.val, by simpa using q.val.property⟩, hq,
            (hst (f q.val.val)).1 q.property.2⟩ 1)
      else 0
    map_add' a b := by
      ext q
      by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i <;> simp [hq, mul_add]
    map_smul' r a := by
      ext q
      by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i
      · simp only [hq, dite_true, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_equivFunOnFinite_symm]
        ring
      · simp [hq] }

variable (hst : ∀ x, -x ∈ t ↔ x ∈ s)

/-- The coefficient at `q` of the chain of `-f` associated with a cochain `a` of `f` of index `i`
is `(-1) ^ ((i + 1).choose 2) * a q` if `q` has index `i` for `f`, and `0` otherwise. -/
@[simp]
theorem dualToNegChain_apply {i k : ℕ} (a : Dual R (MorseGenerators E f i s →₀ R))
    (q : MorseGenerators E (-f) k t) :
    C.dualToNegChain hst i k a q =
      if hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i then
        (-1) ^ (i + 1).choose 2 *
          a (Finsupp.single ⟨⟨q.val.val, by simpa using q.val.property⟩, hq,
            (hst (f q.val.val)).1 q.property.2⟩ 1)
      else 0 :=
  (rfl)

variable {C} (hf : IsMorse 𝓘(ℝ, E) f)

/-- When `i + k = n`, the coefficient at `q` of the chain of `-f` associated with a cochain `a` of
`f` of index `i` is `(-1) ^ ((i + 1).choose 2) * a q`, with `q` read as a generator of `f` through
`TauCeti.MorseGenerators.negEquiv`. -/
theorem dualToNegChain_apply_of_add_eq {i k : ℕ} (hik : i + k = finrank ℝ E)
    (a : Dual R (MorseGenerators E f i s →₀ R)) (q : MorseGenerators E (-f) k t) :
    C.dualToNegChain hst i k a q =
      (-1) ^ (i + 1).choose 2 * a (Finsupp.single (MorseGenerators.negEquiv hf hst hik q) 1) := by
  rw [dualToNegChain_apply]
  split_ifs with hq
  · rfl
  · exact absurd (MorseGenerators.negEquiv hf hst hik q).property.1 hq

include hf in
/-- Outside complementary indices, a cochain of `f` gives the zero chain of `-f`: no critical
point has index `k` for `-f` and index `i` for `f` unless `i + k = n`. -/
theorem dualToNegChain_eq_zero {i k : ℕ} (hik : i + k ≠ finrank ℝ E) :
    C.dualToNegChain hst i k = 0 := by
  ext a q
  rw [dualToNegChain_apply]
  split_ifs with hq
  · have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (by simpa using q.val.property)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact absurd (by rw [← this, q.property.1, hq, add_comm]) hik
  · rfl

include hf in
/-- **Cochains of `f` are chains of `-f`.** In complementary indices `i + k = n`, reading a cochain
of `f` of index `i` with value in `s` as a chain of `-f` of index `k` with value in `t` is an
isomorphism. -/
theorem bijective_dualToNegChain {i k : ℕ} (hik : i + k = finrank ℝ E) :
    Function.Bijective (C.dualToNegChain hst i k) := by
  set e := MorseGenerators.negEquiv hf hst hik
  have hsign : ((-1 : R) ^ (i + 1).choose 2) * (-1) ^ (i + 1).choose 2 = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨fun a b hab ↦ Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_, fun c ↦ ?_⟩
  · -- The values of `a` and `b` at `p` are recovered from the coefficients at `p` read as a
    -- generator of `-f`, since the sign squares to `1`.
    have h := DFunLike.congr_fun hab (e.symm p)
    rw [dualToNegChain_apply_of_add_eq hst hf hik, dualToNegChain_apply_of_add_eq hst hf hik,
      e.apply_symm_apply] at h
    simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, ← mul_assoc, hsign, one_mul] using
      congrArg ((-1 : R) ^ (i + 1).choose 2 * ·) h
  · -- The cochain with values `(-1) ^ ((i + 1).choose 2) * c q` is sent to `c`.
    refine ⟨Finsupp.linearCombination R
      fun p ↦ (-1) ^ (i + 1).choose 2 * c (e.symm p), Finsupp.ext fun q ↦ ?_⟩
    rw [dualToNegChain_apply_of_add_eq hst hf hik, Finsupp.linearCombination_single, one_smul,
      e.symm_apply_apply, ← mul_assoc, hsign, one_mul]

/-! ### The coboundary of `f` is the boundary of `-f` -/

variable (C) {C' : MorseBoundaryCoeffs E (-f) R}
  (hC' : ∀ q p : criticalPoints 𝓘(ℝ, E) (-f), C'.coeff q p =
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
      C.coeff (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q))

include hf hC' in
/-- **The coboundary of `f` is the boundary of `-f`.** If the boundary coefficients `C'` of `-f`
are the transposes of those of `f` up to the sign `(-1) ^ ind_f p`, reading cochains of `f` with
value in `s` as chains of `-f` with value in `t` carries the coboundary `a ↦ a ∘ ∂` of `f` from
index `i` to index `i + 1` to the boundary of `-f` from index `k + 1` to index `k`. The sign of the
transposition is absorbed by the change of the sign `(-1) ^ ((i + 1).choose 2)` from `i` to
`i + 1`. -/
theorem dualToNegChain_comp_dualMap_boundaryOn (i k : ℕ) :
    C.dualToNegChain hst (i + 1) k ∘ₗ (C.boundaryOn s i).dualMap =
      C'.boundaryOn t k ∘ₗ C.dualToNegChain hst i (k + 1) := by
  by_cases hik : i + (k + 1) = finrank ℝ E
  · have := C.finite_morseGenerators i s
    have := Fintype.ofFinite (MorseGenerators E f i s)
    have := C'.finite_morseGenerators (k + 1) t
    have := Fintype.ofFinite (MorseGenerators E (-f) (k + 1) t)
    ext a p
    set P := MorseGenerators.negEquiv hf hst (i := i + 1) (k := k) (by omega) p
    set e := MorseGenerators.negEquiv hf hst (i := i) (k := k + 1) hik
    -- The boundary of `P` is the sum of the generators `q` of index `i` weighted by the boundary
    -- coefficients from `P` to `q`.
    have hb : C.boundaryOn s i (Finsupp.single P 1) =
        ∑ q, C.coeff P.val q.val • Finsupp.single q 1 := by
      ext q
      rw [boundaryOn_single_apply, one_mul, Finset.sum_apply',
        Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    rw [LinearMap.comp_apply, dualToNegChain_apply_of_add_eq hst hf (by omega),
      LinearMap.dualMap_apply, hb, map_sum, LinearMap.comp_apply, boundaryOn_apply,
      Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, Finset.mul_sum]
    refine Fintype.sum_equiv e.symm _ _ fun q ↦ ?_
    have hP : Set.equivOfEq criticalPoints_neg p.val = P.val := rfl
    have hq : Set.equivOfEq criticalPoints_neg (e.symm q).val = q.val :=
      (Set.equivOfEq criticalPoints_neg).apply_symm_apply q.val
    have hind : manifoldMorseIndex 𝓘(ℝ, E) f (p.val : M) = i + 1 := P.property.1
    rw [dualToNegChain_apply_of_add_eq hst hf hik, e.apply_symm_apply, hC', hP, hq, hind,
      map_smul, smul_eq_mul, Nat.choose_succ_succ' (i + 1), Nat.choose_one_right, pow_add]
    ring
  · rw [dualToNegChain_eq_zero hst hf (by omega), dualToNegChain_eq_zero hst hf hik,
      LinearMap.zero_comp, LinearMap.comp_zero]

variable [s.OrdConnected] [t.OrdConnected]

include hf hC' in
/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** It intertwines
the coboundary of the Morse cochain complex of `f` with values in `s` from degree `i` to degree
`i + 1` with the differential of the Morse complex of `-f` with values in `t` from degree `k + 1`
to degree `k`. The maps are bijective only in complementary degrees
(`TauCeti.MorseBoundaryCoeffs.bijective_dualToNegChain`). -/
theorem cochainComplexOn_d_comp_ofHom_dualToNegChain (i k : ℕ) :
    (C.cochainComplexOn s).d i (i + 1) ≫ ModuleCat.ofHom (C.dualToNegChain hst (i + 1) k) =
      ModuleCat.ofHom (C.dualToNegChain hst i (k + 1)) ≫ (C'.complexOn t).d (k + 1) k := by
  rw [cochainComplexOn_d, complexOn_d]
  ext a : 2
  exact LinearMap.congr_fun (C.dualToNegChain_comp_dualMap_boundaryOn hst hf hC' i k) a

include hf hC' in
/-- **Poincaré–Lefschetz duality for the bands of a Morse function.** Let `C'` be boundary
coefficients of `-f` that are the transposes of those of `f` up to the sign `(-1) ^ ind_f p`, and
let `t` be the image of `s` under `x ↦ -x`. For `i + k = n`, reading cochains of `f` as chains of
`-f` identifies the cohomology of the Morse cochain complex of `f` with values in `s` in degree `i`
with the homology of the Morse complex of `-f` with values in `t` in degree `k`. For `s = Ioc a b`
and `t = Ico (-b) (-a)` this is the Morse-theoretic form of the duality between the pairs of
sublevels `({f ≤ b}, {f ≤ a})` and superlevels `({f > a}, {f > b})`. -/
noncomputable def cohomologyOnEquivNegHomologyOn {i k : ℕ} (hik : i + k = finrank ℝ E) :
    (C.cochainComplexOn s).homology i ≃ₗ[R] (C'.complexOn t).homology k :=
  ((C.cochainComplexOn s).homologyIsoOfAntidiagonal (C'.complexOn t)
    (fun i k ↦ ModuleCat.ofHom (C.dualToNegChain hst i k))
    (C.cochainComplexOn_d_comp_ofHom_dualToNegChain hst hf hC')
    (fun _ _ hik ↦ (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_dualToNegChain (C := C) hst hf hik))
    -- The cochains of `f` and the chains of `-f` of index `n + 1` vanish.
    (C.isZero_cochainComplexOn_X_of_finrank_lt s (by omega))
    (C'.isZero_complexOn_X_of_finrank_lt t (by omega)) hik).toLinearEquiv

include hf hC' in
/-- A cocycle of `f` with values in `s`, read as a chain of `-f` with values in `t`, is a cycle of
`-f`. -/
theorem iCycles_comp_ofHom_dualToNegChain_comp_d (i k : ℕ) :
    ((C.cochainComplexOn s).iCycles i ≫ ModuleCat.ofHom (C.dualToNegChain hst i k)) ≫
      (C'.complexOn t).d k (k - 1) = 0 :=
  (C.cochainComplexOn s).iCycles_comp_comp_d_of_comm (C'.complexOn t)
    (fun i k ↦ ModuleCat.ofHom (C.dualToNegChain hst i k))
    (C.cochainComplexOn_d_comp_ofHom_dualToNegChain hst hf hC') i k

/-- **The duality on classes.** For `i + k = n`, the identification of the cohomology of `f` with
values in `s` with the homology of `-f` with values in `t` sends the class of a cocycle of `f` to
the class of the same cocycle read as a cycle of `-f`. -/
theorem cohomologyOnEquivNegHomologyOn_homologyπ {i k : ℕ} (hik : i + k = finrank ℝ E)
    (x : (C.cochainComplexOn s).cycles i) :
    C.cohomologyOnEquivNegHomologyOn hst hf hC' hik ((C.cochainComplexOn s).homologyπ i x) =
      (C'.complexOn t).homologyπ k ((C'.complexOn t).liftCycles
        ((C.cochainComplexOn s).iCycles i ≫ ModuleCat.ofHom (C.dualToNegChain hst i k))
        (k - 1) (by rcases k with _ | k <;> simp)
        (C.iCycles_comp_ofHom_dualToNegChain_comp_d hst hf hC' i k) x) := by
  rw [cohomologyOnEquivNegHomologyOn, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom
    _ _ _ _ _ _ _ hik) x

end MorseBoundaryCoeffs

/-! ### Duality for the mod-two and integral Morse complexes -/

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {s t : Set ℝ} [s.OrdConnected] [t.OrdConnected] (hst : ∀ x, -x ∈ t ↔ x ∈ s)

/-- The mod-two boundary coefficients of `-f` for `-X` are the transposes of those of `f`; the
sign `(-1) ^ ind_f p` is `1` modulo two. -/
theorem IsMorseSmale.morseBoundaryCoeffs_neg_coeff (q p : criticalPoints 𝓘(ℝ, E) (-f)) :
    ((hMS.neg hf).morseBoundaryCoeffs hf.neg).coeff q p =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * (hMS.morseBoundaryCoeffs hf).coeff
        (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q) := by
  rw [IsMorseSmale.morseBoundaryCoeffs_coeff, IsMorseSmale.morseBoundaryCoeffs_coeff,
    hMS.morseBoundaryCoeff_neg hf, show (-1 : ZMod 2) = 1 from rfl, one_pow, one_mul]

/-- **Mod-two duality for the bands of a Morse function.** For a Morse–Smale pseudo-gradient `X`
adapted to a Morse function `f` on a compact manifold of dimension `n`, and `t` the image of `s`
under `x ↦ -x`, the mod-two Morse cohomology of the critical points of `f` with value in `s` in
degree `i` is isomorphic to the mod-two Morse homology of the critical points of `-f` with value in
`t`, for `-X`, in degree `k`, when `i + k = n`. No orientability is assumed. -/
noncomputable def IsMorseSmale.morseCohomologyOnEquivNegHomologyOn {i k : ℕ}
    (hik : i + k = finrank ℝ E) :
    ((hMS.morseBoundaryCoeffs hf).cochainComplexOn s).homology i ≃ₗ[ZMod 2]
      (((hMS.neg hf).morseBoundaryCoeffs hf.neg).complexOn t).homology k :=
  (hMS.morseBoundaryCoeffs hf).cohomologyOnEquivNegHomologyOn hst hf
    (hMS.morseBoundaryCoeffs_neg_coeff hf) hik

variable (𝔬 : MorseOrientation f X) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  {R : Type*} [CommRing R]
  (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0)

/-- **Integral duality for the bands of a Morse function.** For a Morse–Smale pseudo-gradient `X`
adapted to a Morse function `f` on a compact manifold of dimension `n` oriented by `oM`, and `t`
the image of `s` under `x ↦ -x`, the Morse cohomology with coefficients in `R` of the critical
points of `f` with value in `s` in degree `i` is isomorphic to the Morse homology with coefficients
in `R` of the critical points of `-f` with value in `t`, for `-X` and the dual orientation data, in
degree `k`, when `i + k = n`. This is conditional on the hypothesis `hsq` that the Morse boundary
of `f` with coefficients in `R` squares to zero, which builds both complexes. -/
noncomputable def IsMorseSmale.signedMorseCohomologyOnEquivNegHomologyOn {i k : ℕ}
    (hik : i + k = finrank ℝ E) :
    ((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cochainComplexOn s).homology i ≃ₗ[R]
      (((hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
        ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2
          hsq)).complexOn t).homology k :=
  (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cohomologyOnEquivNegHomologyOn hst hf
    (fun q p ↦ by
      rw [signedMorseBoundaryCoeffs_coeff, signedMorseBoundaryCoeffs_coeff,
        hMS.signedMorseBoundaryCoeff_dual 𝔬 hf oM]
      push_cast
      rfl) hik

end IsAdaptedPseudoGradient

end TauCeti
