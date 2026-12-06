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
import TauCeti.Algebra.Ring.Parity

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
  (`TauCeti.MorseGenerators.negEquiv`, in
  `TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.Basic`).
* **Cochains of `f` are chains of `-f`.** Reading a cochain `a` of `f` of index `i` as the chain
  of `-f` whose coefficient at `q` is `(-1) ^ ((i + 1).choose 2) * a q`
  (`TauCeti.MorseBoundaryCoeffs.dualToNegChain`) is an isomorphism when `i + k = n`. Suppose that
  boundary coefficients `C'` of `-f` are the transposes of those of `f` up to the sign
  `(-1) ^ ind_f p`: `C'.coeff q p = (-1) ^ ind_f p * C.coeff p q`. Such coefficients always
  exist, the dual coefficients `TauCeti.MorseBoundaryCoeffs.dual`, and they are the mod-two
  counts of trajectories of `-X`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseBoundaryCoeff_neg`), where the sign is `1`,
  and the integral counts with the dual orientation data on an oriented manifold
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

In the namespace `TauCeti.MorseBoundaryCoeffs`:

* `cochainComplexOn`: the Morse cochain complex of the critical points with value in `s`.
* `dual`: the boundary coefficients of `-f` dual to those of `f`, the transpose with the sign
  `(-1) ^ ind_f p`.
* `dualToNegChain`: a cochain of `f` with values in `s` read as a chain of `-f` with values in
  `t`; `bijective_dualToNegChain`: in complementary indices it is an isomorphism.
* `dualToNegChain_comp_dualMap_boundaryOn`: it carries the coboundary of `f` to the boundary of
  `-f`.
* `cohomologyOnEquivNegHomologyOn`, `cohomologyOnEquivNegHomologyOn_homologyπ`: the duality of
  (co)homology, and its value on classes.
* `cohomologyOnEquivDualHomologyOn`: the duality of (co)homology for the dual coefficients.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseCohomologyOnEquivNegHomologyOn`, `morseCohomologyOnEquivNegHomologyOn_homologyπ`: mod-two
  duality for the bands of a Morse–Smale pseudo-gradient, and its value on classes.
* `signedMorseBoundaryCoeffs_dual`: the signed counts of trajectories of `-X`, for the dual
  orientation data, are the dual coefficients.
* `signedMorseCohomologyOnEquivNegHomologyOn`,
  `signedMorseCohomologyOnEquivNegHomologyOn_homologyπ`: integral duality for the bands of a
  Morse–Smale pseudo-gradient on an oriented manifold, and its value on classes.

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
  have := MorseGenerators.isEmpty_of_finrank_lt (f := f) (s := s) hn
  infer_instance

end OrdConnected

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-! ### The dual boundary coefficients -/

/-- **The dual boundary coefficients.** For a Morse function `f`, the coefficient of `p` in the
boundary of `q` for `-f` is `(-1) ^ ind_f p` times the coefficient of `q` in the boundary of `p`
for `f`. These are boundary coefficients for `-f`: the index of `-f` drops by one from `q` to `p`
exactly when the index of `f` drops by one from `p` to `q`, and the critical value of `-f` drops
from `q` to `p`. The sign makes the boundary square to zero, and makes the cochains of `f` the
chains of `-f` (`TauCeti.MorseBoundaryCoeffs.cohomologyOnEquivDualHomologyOn`). For the signed
counts of trajectories of a pseudo-gradient these are the signed counts for the opposite
pseudo-gradient and the dual orientation data
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeffs_dual`). -/
def dual : MorseBoundaryCoeffs E (-f) R where
  coeff q p := (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
    C.coeff (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q)
  finite_criticalPoints := by
    rw [criticalPoints_neg]
    exact C.finite_criticalPoints
  morseIndex_eq_add_one_of_coeff_ne_zero {q p} hqp :=
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (by simpa using p.property)).manifoldMorseIndex_neg_eq_add_one_of_eq_add_one
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (by simpa using q.property))
      (C.morseIndex_eq_add_one_of_coeff_ne_zero (right_ne_zero_of_mul hqp))
  value_lt_of_coeff_ne_zero {q p} hqp := by
    have h := C.value_lt_of_coeff_ne_zero (right_ne_zero_of_mul hqp)
    simp only [Set.equivOfEq_apply] at h
    simpa using h
  finsum_coeff_mul_coeff q r := by
    have := C.finite_criticalPoints.to_subtype
    let _ := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
    set e := Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f))
    -- A nonzero term has `ind_f r = ind_f p + 1`, so its signs multiply to `-1`.
    have key (p : criticalPoints 𝓘(ℝ, E) (-f)) :
        (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * C.coeff (e p) (e q) *
            ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f r * C.coeff (e r) (e p)) =
          -(C.coeff (e r) (e p) * C.coeff (e p) (e q)) := by
      by_cases h : C.coeff (e r) (e p) = 0
      · simp [h]
      · have hrp := C.morseIndex_eq_add_one_of_coeff_ne_zero h
        simp only [e, Set.equivOfEq_apply] at hrp
        rw [hrp, pow_succ]
        linear_combination (-(C.coeff (e r) (e p) * C.coeff (e p) (e q))) *
          neg_one_pow_mul_neg_one_pow (α := R) (manifoldMorseIndex 𝓘(ℝ, E) f p)
    simp only [key, finsum_neg_distrib, neg_eq_zero]
    rw [finsum_comp_equiv e (f := fun p ↦ C.coeff (e r) p * C.coeff p (e q))]
    exact C.finsum_coeff_mul_coeff (e r) (e q)

/-- The coefficient of `p` in the boundary of `q` for the dual coefficients is `(-1) ^ ind_f p`
times the coefficient of `q` in the boundary of `p` for `f`. -/
@[simp]
theorem dual_coeff (q p : criticalPoints 𝓘(ℝ, E) (-f)) :
    (C.dual hf).coeff q p = (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
      C.coeff (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q) :=
  (rfl)

/-! ### Cochains of `f` as chains of `-f` -/

variable {s t : Set ℝ} (hst : ∀ x, -x ∈ t ↔ x ∈ s)

/-- **A cochain of `f` read as a chain of `-f`.** Let `f` be a Morse function and `t` the image of
`s` under `x ↦ -x`. In complementary indices `i + k = n`, the coefficient at a critical point `q`
of index `k` for `-f` with value in `t` of the chain associated with a linear form `a` on the
chains of `f` of index `i` with value in `s` is `(-1) ^ ((i + 1).choose 2) * a q`, with `q` read as
a generator of `f` through `TauCeti.MorseGenerators.negEquiv`
(`TauCeti.MorseBoundaryCoeffs.dualToNegChain_apply_of_add_eq`); this is an isomorphism
(`TauCeti.MorseBoundaryCoeffs.bijective_dualToNegChain`). Otherwise the map is zero
(`TauCeti.MorseBoundaryCoeffs.dualToNegChain_eq_zero`). The sign makes it carry the coboundary of
`f` to the boundary of `-f` (`TauCeti.MorseBoundaryCoeffs.dualToNegChain_comp_dualMap_boundaryOn`).
-/
def dualToNegChain (i k : ℕ) :
    Dual R (MorseGenerators E f i s →₀ R) →ₗ[R] (MorseGenerators E (-f) k t →₀ R) :=
  if hik : i + k = finrank ℝ E then
    haveI := C.finite_morseGenerators i s
    haveI := Finite.of_equiv _ (MorseGenerators.negEquiv hf hst hik).symm
    -- A linear form is its family of values on the generators, reindexed along `negEquiv`.
    ((Finsupp.llift R R R _).symm ≪≫ₗ
      LinearEquiv.funCongrLeft R R (MorseGenerators.negEquiv hf hst hik) ≪≫ₗ
      (Finsupp.linearEquivFunOnFinite R R _).symm ≪≫ₗ
      LinearEquiv.smulOfUnit ((-1) ^ (i + 1).choose 2)).toLinearMap
  else 0

/-- When `i + k = n`, the coefficient at `q` of the chain of `-f` associated with a cochain `a` of
`f` of index `i` is `(-1) ^ ((i + 1).choose 2) * a q`, with `q` read as a generator of `f` through
`TauCeti.MorseGenerators.negEquiv`. -/
theorem dualToNegChain_apply_of_add_eq {i k : ℕ} (hik : i + k = finrank ℝ E)
    (a : Dual R (MorseGenerators E f i s →₀ R)) (q : MorseGenerators E (-f) k t) :
    C.dualToNegChain hf hst i k a q =
      (-1) ^ (i + 1).choose 2 * a (Finsupp.single (MorseGenerators.negEquiv hf hst hik q) 1) := by
  simp [dualToNegChain, hik, LinearEquiv.smulOfUnit, Units.smul_def, LinearMap.funLeft_apply]

/-- Outside complementary indices, a cochain of `f` gives the zero chain of `-f`. -/
theorem dualToNegChain_eq_zero {i k : ℕ} (hik : i + k ≠ finrank ℝ E) :
    C.dualToNegChain hf hst i k = 0 :=
  dite_eq_right hik

/-- **Cochains of `f` are chains of `-f`.** In complementary indices `i + k = n`, reading a cochain
of `f` of index `i` with value in `s` as a chain of `-f` of index `k` with value in `t` is an
isomorphism. -/
theorem bijective_dualToNegChain {i k : ℕ} (hik : i + k = finrank ℝ E) :
    Function.Bijective (C.dualToNegChain hf hst i k) := by
  rw [dualToNegChain, dite_eq_left hik]
  exact LinearEquiv.bijective _

/-! ### The coboundary of `f` is the boundary of `-f` -/

variable {C' : MorseBoundaryCoeffs E (-f) R}
  (hC' : ∀ q p : criticalPoints 𝓘(ℝ, E) (-f), C'.coeff q p =
    (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
      C.coeff (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q))

include hC' in
/-- **The coboundary of `f` is the boundary of `-f`.** If the boundary coefficients `C'` of `-f`
are the transposes of those of `f` up to the sign `(-1) ^ ind_f p`, reading cochains of `f` with
value in `s` as chains of `-f` with value in `t` carries the coboundary `a ↦ a ∘ ∂` of `f` from
index `i` to index `i + 1` to the boundary of `-f` from index `k + 1` to index `k`. The sign of the
transposition is absorbed by the change of the sign `(-1) ^ ((i + 1).choose 2)` from `i` to
`i + 1`. -/
theorem dualToNegChain_comp_dualMap_boundaryOn (i k : ℕ) :
    C.dualToNegChain hf hst (i + 1) k ∘ₗ (C.boundaryOn s i).dualMap =
      C'.boundaryOn t k ∘ₗ C.dualToNegChain hf hst i (k + 1) := by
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
    rw [LinearMap.comp_apply, C.dualToNegChain_apply_of_add_eq hf hst (by omega),
      LinearMap.dualMap_apply, hb, map_sum, LinearMap.comp_apply, boundaryOn_apply_eq_sum,
      Finset.mul_sum]
    refine Fintype.sum_equiv e.symm _ _ fun q ↦ ?_
    -- `P` and `e.symm q` are `p` and `q` read as generators of `f`.
    have hP : Set.equivOfEq criticalPoints_neg p.val = P.val := Subtype.ext (by simp [P])
    have hq : Set.equivOfEq criticalPoints_neg (e.symm q).val = q.val := Subtype.ext (by simp [e])
    have hind : manifoldMorseIndex 𝓘(ℝ, E) f (p.val : M) = i + 1 := by simpa [P] using P.property.1
    rw [C.dualToNegChain_apply_of_add_eq hf hst hik, e.apply_symm_apply, hC', hP, hq, hind,
      map_smul, smul_eq_mul, neg_one_pow_add_one_choose_two (i + 1)]
    ring
  · rw [C.dualToNegChain_eq_zero hf hst (by omega), C.dualToNegChain_eq_zero hf hst hik,
      LinearMap.zero_comp, LinearMap.comp_zero]

variable [s.OrdConnected] [t.OrdConnected]

include hC' in
/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** It intertwines
the coboundary of the Morse cochain complex of `f` with values in `s` from degree `i` to degree
`i + 1` with the differential of the Morse complex of `-f` with values in `t` from degree `k + 1`
to degree `k`. The maps are bijective only in complementary degrees
(`TauCeti.MorseBoundaryCoeffs.bijective_dualToNegChain`). -/
theorem cochainComplexOn_d_comp_ofHom_dualToNegChain (i k : ℕ) :
    (C.cochainComplexOn s).d i (i + 1) ≫ ModuleCat.ofHom (C.dualToNegChain hf hst (i + 1) k) =
      ModuleCat.ofHom (C.dualToNegChain hf hst i (k + 1)) ≫ (C'.complexOn t).d (k + 1) k := by
  rw [cochainComplexOn_d, complexOn_d]
  ext a : 2
  exact LinearMap.congr_fun (C.dualToNegChain_comp_dualMap_boundaryOn hf hst hC' i k) a

include hC' in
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
    (fun i k ↦ ModuleCat.ofHom (C.dualToNegChain hf hst i k))
    (C.cochainComplexOn_d_comp_ofHom_dualToNegChain hf hst hC')
    (fun _ _ hik ↦ (ConcreteCategory.isIso_iff_bijective _).2
      (C.bijective_dualToNegChain hf hst hik))
    -- The cochains of `f` and the chains of `-f` of index `n + 1` vanish.
    (C.isZero_cochainComplexOn_X_of_finrank_lt s (by omega))
    (C'.isZero_complexOn_X_of_finrank_lt t (by omega)) hik).toLinearEquiv

include hC' in
/-- A cocycle of `f` with values in `s`, read as a chain of `-f` with values in `t`, is a cycle of
`-f`. -/
theorem iCycles_comp_ofHom_dualToNegChain_comp_d (i k : ℕ) :
    ((C.cochainComplexOn s).iCycles i ≫ ModuleCat.ofHom (C.dualToNegChain hf hst i k)) ≫
      (C'.complexOn t).d k (k - 1) = 0 :=
  (C.cochainComplexOn s).iCycles_comp_comp_d_of_comm (C'.complexOn t)
    (fun i k ↦ ModuleCat.ofHom (C.dualToNegChain hf hst i k))
    (C.cochainComplexOn_d_comp_ofHom_dualToNegChain hf hst hC') i k

/-- **The duality on classes.** For `i + k = n`, the identification of the cohomology of `f` with
values in `s` with the homology of `-f` with values in `t` sends the class of a cocycle of `f` to
the class of the same cocycle read as a cycle of `-f`. -/
theorem cohomologyOnEquivNegHomologyOn_homologyπ {i k : ℕ} (hik : i + k = finrank ℝ E)
    (x : (C.cochainComplexOn s).cycles i) :
    C.cohomologyOnEquivNegHomologyOn hf hst hC' hik ((C.cochainComplexOn s).homologyπ i x) =
      (C'.complexOn t).homologyπ k ((C'.complexOn t).liftCycles
        ((C.cochainComplexOn s).iCycles i ≫ ModuleCat.ofHom (C.dualToNegChain hf hst i k))
        (k - 1) (by rcases k with _ | k <;> simp)
        (C.iCycles_comp_ofHom_dualToNegChain_comp_d hf hst hC' i k) x) := by
  rw [cohomologyOnEquivNegHomologyOn, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom
    _ _ _ _ _ _ _ hik) x

/-- **Duality for the dual coefficients.** For `i + k = n` and `t` the image of `s` under
`x ↦ -x`, the cohomology of the Morse cochain complex of `f` with values in `s` in degree `i` is
the homology of the Morse complex of `-f` with values in `t` in degree `k`, for the dual boundary
coefficients `TauCeti.MorseBoundaryCoeffs.dual`. For `s = Ioc a b` and `t = Ico (-b) (-a)` this is
the Morse-theoretic form of Lefschetz duality for the cobordism `f⁻¹[a, b]` between its two
ends. -/
noncomputable def cohomologyOnEquivDualHomologyOn {i k : ℕ} (hik : i + k = finrank ℝ E) :
    (C.cochainComplexOn s).homology i ≃ₗ[R] ((C.dual hf).complexOn t).homology k :=
  C.cohomologyOnEquivNegHomologyOn hf hst (C.dual_coeff hf) hik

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
    hMS.morseBoundaryCoeff_neg hf, CharTwo.neg_one_eq_one, one_pow, one_mul]

/-- **Mod-two duality for the bands of a Morse function.** For a Morse–Smale pseudo-gradient `X`
adapted to a Morse function `f` on a compact manifold of dimension `n`, and `t` the image of `s`
under `x ↦ -x`, the mod-two Morse cohomology of the critical points of `f` with value in `s` in
degree `i` is isomorphic to the mod-two Morse homology of the critical points of `-f` with value in
`t`, for `-X`, in degree `k`, when `i + k = n`. No orientability is assumed. -/
noncomputable def IsMorseSmale.morseCohomologyOnEquivNegHomologyOn {i k : ℕ}
    (hik : i + k = finrank ℝ E) :
    ((hMS.morseBoundaryCoeffs hf).cochainComplexOn s).homology i ≃ₗ[ZMod 2]
      (((hMS.neg hf).morseBoundaryCoeffs hf.neg).complexOn t).homology k :=
  (hMS.morseBoundaryCoeffs hf).cohomologyOnEquivNegHomologyOn hf hst
    (hMS.morseBoundaryCoeffs_neg_coeff hf) hik

/-- **Mod-two duality on classes.** The mod-two duality for the bands of a Morse function sends the
class of a cocycle of `f` to the class of the same cocycle read as a cycle of `-f`. -/
theorem IsMorseSmale.morseCohomologyOnEquivNegHomologyOn_homologyπ {i k : ℕ}
    (hik : i + k = finrank ℝ E)
    (x : ((hMS.morseBoundaryCoeffs hf).cochainComplexOn s).cycles i) :
    hMS.morseCohomologyOnEquivNegHomologyOn hf hst hik
        (((hMS.morseBoundaryCoeffs hf).cochainComplexOn s).homologyπ i x) =
      (((hMS.neg hf).morseBoundaryCoeffs hf.neg).complexOn t).homologyπ k
        ((((hMS.neg hf).morseBoundaryCoeffs hf.neg).complexOn t).liftCycles
          (((hMS.morseBoundaryCoeffs hf).cochainComplexOn s).iCycles i ≫
            ModuleCat.ofHom ((hMS.morseBoundaryCoeffs hf).dualToNegChain hf hst i k))
          (k - 1) (by rcases k with _ | k <;> simp)
          ((hMS.morseBoundaryCoeffs hf).iCycles_comp_ofHom_dualToNegChain_comp_d hf hst
            (hMS.morseBoundaryCoeffs_neg_coeff hf) i k) x) :=
  (hMS.morseBoundaryCoeffs hf).cohomologyOnEquivNegHomologyOn_homologyπ hf hst
    (hMS.morseBoundaryCoeffs_neg_coeff hf) hik x

variable (𝔬 : MorseOrientation f X) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
  {R : Type*} [CommRing R]
  (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0)

/-- The integral boundary coefficients of `-f` for `-X` and the dual orientation data are the
transposes of those of `f` up to the sign `(-1) ^ ind_f p`. -/
theorem IsMorseSmale.signedMorseBoundaryCoeffs_dual_coeff (q p : criticalPoints 𝓘(ℝ, E) (-f)) :
    ((hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
        ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2
          hsq)).coeff q p =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).coeff
        (Set.equivOfEq criticalPoints_neg p) (Set.equivOfEq criticalPoints_neg q) := by
  rw [signedMorseBoundaryCoeffs_coeff, signedMorseBoundaryCoeffs_coeff,
    hMS.signedMorseBoundaryCoeff_dual 𝔬 hf oM]
  simp

/-- **The signed counts of trajectories of `-X` are the dual coefficients.** On a manifold
oriented by `oM`, the boundary coefficients of `-f` given by the signed counts of trajectories of
the opposite pseudo-gradient `-X`, for the dual orientation data, are the coefficients dual to the
signed counts of trajectories of `X`. -/
theorem IsMorseSmale.signedMorseBoundaryCoeffs_dual :
    (hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
        ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2 hsq) =
      (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).dual hf :=
  MorseBoundaryCoeffs.ext (funext₂ (hMS.signedMorseBoundaryCoeffs_dual_coeff hf 𝔬 oM hsq))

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
  (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cohomologyOnEquivNegHomologyOn hf hst
    (hMS.signedMorseBoundaryCoeffs_dual_coeff hf 𝔬 oM hsq) hik

/-- **Integral duality on classes.** The integral duality for the bands of a Morse function sends
the class of a cocycle of `f` to the class of the same cocycle read as a cycle of `-f`. -/
theorem IsMorseSmale.signedMorseCohomologyOnEquivNegHomologyOn_homologyπ {i k : ℕ}
    (hik : i + k = finrank ℝ E)
    (x : ((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cochainComplexOn s).cycles i) :
    hMS.signedMorseCohomologyOnEquivNegHomologyOn hf hst 𝔬 oM hsq hik
        (((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cochainComplexOn s).homologyπ i x) =
      (((hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
        ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2
          hsq)).complexOn t).homologyπ k
        ((((hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
          ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2
            hsq)).complexOn t).liftCycles
          (((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cochainComplexOn s).iCycles i ≫
            ModuleCat.ofHom ((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).dualToNegChain hf hst i k))
          (k - 1) (by rcases k with _ | k <;> simp)
          ((hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).iCycles_comp_ofHom_dualToNegChain_comp_d hf
            hst (hMS.signedMorseBoundaryCoeffs_dual_coeff hf 𝔬 oM hsq) i k) x) :=
  (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).cohomologyOnEquivNegHomologyOn_homologyπ hf hst
    (hMS.signedMorseBoundaryCoeffs_dual_coeff hf 𝔬 oM hsq) hik x

end IsAdaptedPseudoGradient

end TauCeti
