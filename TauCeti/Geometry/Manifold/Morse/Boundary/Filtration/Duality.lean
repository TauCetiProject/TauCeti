/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LinearYonedaObj
public import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.Integral
import TauCeti.Algebra.Homology.CochainComplex.Antidiagonal
import TauCeti.Algebra.Ring.Parity

/-!
# Duality for the Morse complexes of bands

Let `f` be a Morse function on a manifold of dimension `n`, and `C` boundary coefficients for `f`
with values in a commutative ring `R` (`TauCeti.MorseBoundaryCoeffs`), such as the signed counts
of trajectories of a Morse–Smale pseudo-gradient. The opposite function `-f` has the same critical
points, with indices `n - ind_f`, and its critical values are the negatives of those of `f`. This
file shows that the cochains of the Morse complex of `f` with critical values in a set `s` are the
chains of the Morse complex of `-f` with critical values in `-s`, in complementary degrees.

* **The dual coefficients.** The transpose of `C` with the sign `(-1) ^ ind_f p` at each
  critical point `p`, `(C.dual hf).coeff q p = (-1) ^ ind_f p * C.coeff p q`, is a system of
  boundary coefficients for `-f` (`TauCeti.MorseBoundaryCoeffs.dual`). It is the system of signed
  trajectory counts of `-X` for the dual orientation data, on an oriented manifold
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeffs_dual`).
* **Cochains of `f` are chains of `-f`.** Reading an `R`-linear map `a` from the chains of `f` of
  index `i` with values in `s` to `R` as the chain of `-f` of index `k` with values in `t = -s`
  whose coefficient at `q` is `a q * (-1) ^ ((i + 1).choose 2)`
  (`TauCeti.MorseBoundaryCoeffs.cochainToNegChain`) is an isomorphism when `i + k = n`, and
  carries the coboundary `a ↦ a ∘ ∂` of `f` to the boundary of `-f`
  (`TauCeti.MorseBoundaryCoeffs.cochainToNegChain_comp_boundaryOn`).
* **Duality.** Hence the cohomology of `Hom_R(C(s), R)` in degree `i` is isomorphic to the homology
  of the Morse complex of `-f` with values in `-s` in degree `k`, for `i + k = n`
  (`TauCeti.MorseBoundaryCoeffs.cohomologyEquivNegHomology`).

For a band `s = (a, b]` of `f` with `a` and `b` regular values, `W = f⁻¹[a, b]` is a cobordism from
`∂₀W = f⁻¹(a)` to `∂₁W = f⁻¹(b)`, and the Morse complex of `f` with values in `(a, b]` is the
quotient of the Morse complexes of the sublevels `f ≤ b` and `f ≤ a`
(`TauCeti.MorseBoundaryCoeffs.bandSequence_shortExact`): it is the Morse model of the pair
`(W, ∂₀W)`. Its negative `-s = [-b, -a)` (`Set.neg_Ioc`) is the corresponding band of `-f`, whose
Morse complex is the Morse model of `(W, ∂₁W)`; the CW models of these two pairs, with cells of
complementary dimensions, are `TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_band` and
`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_upperBand`. So the duality above is the
Morse-theoretic form of Lefschetz duality `H^i(W, ∂₀W; R) ≅ H_{n - i}(W, ∂₁W; R)` for the
oriented cobordism `W`. For `s = univ` it is the analogue, for the `R`-dual of the Morse complex
over `R`, of Poincaré duality for the integral Morse complex of a closed manifold
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegHomology`), with the
same signs. Identifying these complexes with singular (co)homology needs the comparison of Morse
and singular homology, which is not made here.

## Main declarations

* `TauCeti.IsMorse.morseGeneratorsNegEquiv`: the critical points of `-f` of index `j` with value in
  `-s` are those of `f` of index `k` with value in `s`, for `j + k = n`.

In the namespace `TauCeti.MorseBoundaryCoeffs`:

* `dual`: the boundary coefficients of `-f` dual to those of `f`.
* `cochainToNegChain`: a cochain of `f` with values in `s`, read as a chain of `-f` with values in
  `-s`; `bijective_cochainToNegChain`: in complementary degrees it is an isomorphism;
  `cochainToNegChain_comp_boundaryOn`: it carries the coboundary of `f` to the boundary of `-f`.
* `cohomologyEquivNegHomology`: the cohomology of the Morse complex of `f` with values in `s` in
  degree `i` is the homology of that of `-f` with values in `-s` in degree `k`, for `i + k = n`;
  `cohomologyEquivNegHomology_homologyπ` computes it on the class of a cocycle.

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeffs_dual`: the signed counts
  of trajectories of `-X`, for the dual orientation data, are the dual coefficients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` is the dual complex),
  and §6.4 (the filtration of the Morse complex by critical values).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients and Poincaré duality).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}

/-! ### Generators of complementary index -/

namespace IsMorse

variable (hf : IsMorse 𝓘(ℝ, E) f) {s t : Set ℝ}

include hf in
/-- At a critical point of a Morse function `f`, the index of `-f` is `j` exactly when the index of
`f` is `k`, for `j + k = dim M`. -/
theorem manifoldMorseIndex_neg_eq_iff {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) {j k : ℕ}
    (hjk : j + k = finrank ℝ E) :
    manifoldMorseIndex 𝓘(ℝ, E) (-f) x = j ↔ manifoldMorseIndex 𝓘(ℝ, E) f x = k := by
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- **Critical points of complementary index in opposite sets.** For a Morse function `f` and
`t = -s`, the critical points of `-f` of index `j` with value in `t` are the critical points of `f`
of index `k` with value in `s`, when `j + k = dim M`. -/
def morseGeneratorsNegEquiv {j k : ℕ} (hjk : j + k = finrank ℝ E) (hst : -s = t) :
    MorseGenerators E (-f) j t ≃ MorseGenerators E f k s where
  toFun p := ⟨Set.equivOfEq criticalPoints_neg p.val,
      (hf.manifoldMorseIndex_neg_eq_iff (by simpa using p.val.property) hjk).1 p.property.1, by
      subst hst
      simpa using p.property.2⟩
  invFun q := ⟨(Set.equivOfEq criticalPoints_neg).symm q.val,
      (hf.manifoldMorseIndex_neg_eq_iff q.val.property hjk).2 q.property.1, by
      subst hst
      simpa using q.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `TauCeti.IsMorse.morseGeneratorsNegEquiv` does not move the underlying
point. -/
@[simp]
theorem coe_morseGeneratorsNegEquiv_apply {j k : ℕ} (hjk : j + k = finrank ℝ E) (hst : -s = t)
    (p : MorseGenerators E (-f) j t) :
    ((hf.morseGeneratorsNegEquiv hjk hst p).val : M) = p.val :=
  (rfl)

/-- The inverse of `TauCeti.IsMorse.morseGeneratorsNegEquiv` does not move the underlying point. -/
@[simp]
theorem coe_morseGeneratorsNegEquiv_symm_apply {j k : ℕ} (hjk : j + k = finrank ℝ E)
    (hst : -s = t) (q : MorseGenerators E f k s) :
    (((hf.morseGeneratorsNegEquiv hjk hst).symm q).val : M) = q.val :=
  (rfl)

end IsMorse

/-! ### The dual boundary coefficients -/

namespace MorseBoundaryCoeffs

variable {R : Type v} [CommRing R] (C : MorseBoundaryCoeffs E f R) (hf : IsMorse 𝓘(ℝ, E) f)

/-- **The dual boundary coefficients.** For a Morse function `f`, the coefficient of `p` in the
boundary of `q` for `-f` is `(-1) ^ ind_f p` times the coefficient of `q` in the boundary of `p`
for `f`. These are boundary coefficients for `-f`: the index of `-f` rises by one from `q` to `p`
exactly when the index of `f` drops by one from `p` to `q`, and the critical value of `-f` drops
from `q` to `p`. The sign makes the boundary square to zero, and makes the cochains of `f` the
chains of `-f` (`TauCeti.MorseBoundaryCoeffs.cochainToNegChain_comp_boundaryOn`). For the signed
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

variable {s t : Set ℝ}

/-- **A cochain of `f` read as a chain of `-f`.** For a Morse function `f` and `t = -s`, the
coefficient at a critical point `q` of index `k` for `-f` with value in `t` of the chain associated
with an `R`-linear map `a` from the chains of `f` of index `i` with values in `s` to `R` is
`a q * (-1) ^ ((i + 1).choose 2)` when `k + i = dim M`, with `q` read as a critical point of `f`
of index `i` with value in `s` (`TauCeti.IsMorse.morseGeneratorsNegEquiv`). Otherwise the chain
is zero. In complementary degrees this is an isomorphism
(`TauCeti.MorseBoundaryCoeffs.bijective_cochainToNegChain`), and the sign makes it carry the
coboundary of `f` to the boundary of `-f`
(`TauCeti.MorseBoundaryCoeffs.cochainToNegChain_comp_boundaryOn`). -/
def cochainToNegChain (hst : -s = t) (i k : ℕ) :
    (ModuleCat.of R (MorseGenerators E f i s →₀ R) ⟶ ModuleCat.of R (ULift.{u} R)) →ₗ[R]
      (MorseGenerators E (-f) k t →₀ R) :=
  haveI := (C.dual hf).finite_morseGenerators k t
  if hik : k + i = finrank ℝ E then
    { toFun a := Finsupp.equivFunOnFinite.symm fun q ↦
        (a.hom (Finsupp.single (hf.morseGeneratorsNegEquiv hik hst q) 1)).down *
          (-1) ^ (i + 1).choose 2
      map_add' a b := by
        ext q
        simp [add_mul]
      map_smul' r a := by
        ext q
        simp [mul_assoc] }
  else 0

/-- In complementary degrees, the coefficient at `q` of the chain of `-f` associated with a cochain
`a` of `f` of index `i` is `a q * (-1) ^ ((i + 1).choose 2)`. -/
theorem cochainToNegChain_apply (hst : -s = t) {i k : ℕ} (hik : k + i = finrank ℝ E)
    (a : ModuleCat.of R (MorseGenerators E f i s →₀ R) ⟶ ModuleCat.of R (ULift.{u} R))
    (q : MorseGenerators E (-f) k t) :
    C.cochainToNegChain hf hst i k a q =
      (a.hom (Finsupp.single (hf.morseGeneratorsNegEquiv hik hst q) 1)).down *
        (-1) ^ (i + 1).choose 2 := by
  simp [cochainToNegChain, hik]

/-- Outside complementary degrees, a cochain of `f` gives the zero chain of `-f`. -/
theorem cochainToNegChain_eq_zero (hst : -s = t) {i k : ℕ} (hik : k + i ≠ finrank ℝ E) :
    C.cochainToNegChain hf hst i k = 0 :=
  dite_eq_right_iff.2 fun h ↦ absurd h hik

/-- **Cochains of `f` are chains of `-f`.** In complementary degrees `k + i = dim M`, reading a
cochain of `f` of index `i` with values in `s` as a chain of `-f` of index `k` with values in
`-s` is an isomorphism. -/
theorem bijective_cochainToNegChain (hst : -s = t) {i k : ℕ} (hik : k + i = finrank ℝ E) :
    Function.Bijective (C.cochainToNegChain hf hst i k) := by
  set e := hf.morseGeneratorsNegEquiv hik hst
  refine ⟨fun a b hab ↦ ModuleCat.hom_ext
    (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (ULift.ext ?_)), fun c ↦ ?_⟩
  · -- The values of `a` and `b` at `p` are recovered from the coefficients at `p` read as a
    -- critical point of `-f`, since the sign squares to `1`.
    have h := congrArg (· * (-1) ^ (i + 1).choose 2) (DFunLike.congr_fun hab (e.symm p))
    simp only [cochainToNegChain_apply C hf hst hik, e, Equiv.apply_symm_apply, mul_assoc,
      neg_one_pow_mul_neg_one_pow, mul_one] at h
    simpa using h
  · -- The cochain with values `c q * (-1) ^ ((i + 1).choose 2)` is sent to `c`.
    refine ⟨ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ Finsupp.linearCombination R
      fun p ↦ c (e.symm p) * (-1) ^ (i + 1).choose 2), Finsupp.ext fun q ↦ ?_⟩
    rw [cochainToNegChain_apply C hf hst hik, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Finsupp.linearCombination_single, one_smul, e.symm_apply_apply]
    simp [mul_assoc, neg_one_pow_mul_neg_one_pow]

/-- **The coboundary of `f` is the boundary of `-f`.** Reading cochains of `f` with values in `s`
as chains of `-f` with values in `-s` carries the coboundary `a ↦ a ∘ ∂` of `f` from index `i` to
index `i + 1` to the boundary of `-f` for the dual coefficients from index `k + 1` to index `k`.
The sign `(-1) ^ ind_f p` of the dual coefficients is absorbed by the change of the sign
`(-1) ^ ((i + 1).choose 2)` from `i` to `i + 1`. -/
theorem cochainToNegChain_comp_boundaryOn (hst : -s = t) (i k : ℕ)
    (a : ModuleCat.of R (MorseGenerators E f i s →₀ R) ⟶ ModuleCat.of R (ULift.{u} R)) :
    C.cochainToNegChain hf hst (i + 1) k (ModuleCat.ofHom (C.boundaryOn s i) ≫ a) =
      (C.dual hf).boundaryOn t k (C.cochainToNegChain hf hst i (k + 1) a) := by
  by_cases hik : k + (i + 1) = finrank ℝ E
  · have := C.finite_morseGenerators i s
    have := (C.dual hf).finite_morseGenerators (k + 1) t
    let _ := Fintype.ofFinite (MorseGenerators E f i s)
    let _ := Fintype.ofFinite (MorseGenerators E (-f) (k + 1) t)
    set e := hf.morseGeneratorsNegEquiv (j := k + 1) (k := i) (by omega) hst
    ext q
    have hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i + 1 :=
      (hf.morseGeneratorsNegEquiv hik hst q).property.1
    -- The value of `a` on the boundary of `q` is the sum of its values at the critical points `r`
    -- of index `i` weighted by the boundary coefficients from `q` to `r`.
    have hlin (c : MorseGenerators E f i s →₀ R) :
        (a.hom c).down = ∑ r, c r * (a.hom (Finsupp.single r 1)).down := by
      conv_lhs => rw [← Finsupp.univ_sum_single c]
      rw [← ULift.moduleEquiv_apply (R := R), map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finsupp.smul_single_one, map_smul, map_smul]
      simp
    simp only [cochainToNegChain_apply C hf hst hik, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply]
    rw [hlin, boundaryOn_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _, Finset.sum_mul]
    refine Fintype.sum_equiv e.symm _ _ fun r ↦ ?_
    simp only [boundaryOn_single_apply, one_mul, e, Equiv.apply_symm_apply, dual_coeff,
      cochainToNegChain_apply C hf hst (by omega : k + 1 + i = _)]
    -- The coefficients agree, as `TauCeti.IsMorse.morseGeneratorsNegEquiv` does not move the
    -- underlying critical points, and what remains is the comparison of the signs.
    have hc : C.coeff (Set.equivOfEq criticalPoints_neg q.val)
        (Set.equivOfEq criticalPoints_neg (e.symm r).val) =
          C.coeff (hf.morseGeneratorsNegEquiv hik hst q).val r.val :=
      congrArg₂ C.coeff (Subtype.ext (by simp)) (Subtype.ext (by simp [e]))
    rw [hc, hq, Nat.choose_succ_succ' (i + 1), Nat.choose_one_right, pow_add]
    ring
  · rw [C.cochainToNegChain_eq_zero hf hst hik, C.cochainToNegChain_eq_zero hf hst (by omega),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** It intertwines
the coboundary of `Hom_R(C(s), R)` from degree `i` to degree `i + 1` with the differential of the
Morse complex of `-f` with values in `-s` from degree `k + 1` to degree `k`. -/
theorem linearYonedaObj_d_comp_ofHom_cochainToNegChain [s.OrdConnected] [t.OrdConnected]
    (hst : -s = t) (i k : ℕ) :
    ((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).d i (i + 1) ≫
        ModuleCat.ofHom (C.cochainToNegChain hf hst (i + 1) k) =
      ModuleCat.ofHom (C.cochainToNegChain hf hst i (k + 1)) ≫
        ((C.dual hf).complexOn t).d (k + 1) k := by
  ext a : 2
  simp only [ChainComplex.linearYonedaObj_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, complexOn_d]
  exact C.cochainToNegChain_comp_boundaryOn hf hst i k a

/-- **Duality for the Morse complexes of opposite sets.** For a Morse function `f` on a manifold of
dimension `n`, `t = -s` and `i + k = n`, reading cochains of `f` as chains of `-f` identifies the
cohomology in degree `i` of `Hom_R(C(s), R)`, for the Morse complex `C(s)` of `f` with critical
values in `s`, with the homology in degree `k` of the Morse complex of `-f` with critical values in
`t`, for the dual coefficients. For a band `s = (a, b]` of `f`, `t = [-b, -a)` (`Set.neg_Ioc`) is
the corresponding band of `-f`, and this is the Morse-theoretic form of Lefschetz duality for the
cobordism `f⁻¹[a, b]` between its two ends. -/
def cohomologyEquivNegHomology [s.OrdConnected] [t.OrdConnected] (hst : -s = t) {i k : ℕ}
    (hik : i + k = finrank ℝ E) :
    ((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).homology i ≃ₗ[R]
      ((C.dual hf).complexOn t).homology k :=
  ((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).homologyIsoOfAntidiagonal
    ((C.dual hf).complexOn t)
    (fun i k ↦ ModuleCat.ofHom (C.cochainToNegChain hf hst i k))
    (C.linearYonedaObj_d_comp_ofHom_cochainToNegChain hf hst)
    (fun _ _ hik ↦ (ConcreteCategory.isIso_iff_bijective _).2
      (C.bijective_cochainToNegChain hf hst (by omega)))
    -- No critical point has index `n + 1`, for `f` or for `-f`.
    (by
      have := isEmpty_morseGenerators_finrank_add_one (E := E) (f := f) s
      have : Subsingleton ((C.complexOn s).X (finrank ℝ E + 1) ⟶ ModuleCat.of R (ULift.{u} R)) :=
        ⟨fun a b ↦ ((ModuleCat.isZero_iff_subsingleton).2
          (inferInstanceAs (Subsingleton (MorseGenerators E f _ s →₀ R)))).eq_of_src a b⟩
      -- The term of `Hom_R(C(s), R)` is the module of these morphisms only by definition of
      -- `ChainComplex.linearYonedaObj`, so the instance is supplied explicitly.
      exact @ModuleCat.isZero_of_subsingleton R _ _ this)
    (by
      have := isEmpty_morseGenerators_finrank_add_one (E := E) (f := -f) t
      rw [complexOn_X, ModuleCat.isZero_iff_subsingleton]
      infer_instance)
    hik |>.toLinearEquiv

/-- A cocycle of `Hom_R(C(s), R)` of degree `i`, read as a chain of `-f` of index `k`, is a cycle
of the Morse complex of `-f` with values in `-s`. -/
theorem iCycles_comp_ofHom_cochainToNegChain_comp_d [s.OrdConnected] [t.OrdConnected]
    (hst : -s = t) (i k : ℕ) :
    (((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).iCycles i ≫
        ModuleCat.ofHom (C.cochainToNegChain hf hst i k)) ≫
      ((C.dual hf).complexOn t).d k (k - 1) = 0 :=
  ((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).iCycles_comp_comp_d_of_comm
    ((C.dual hf).complexOn t) (fun i k ↦ ModuleCat.ofHom (C.cochainToNegChain hf hst i k))
    (C.linearYonedaObj_d_comp_ofHom_cochainToNegChain hf hst) i k

/-- **Duality on classes.** For `i + k = n`, the identification of the cohomology of
`Hom_R(C(s), R)` with the homology of the Morse complex of `-f` with values in `-s` sends the class
of a cocycle to the class of the same cocycle read as a cycle of `-f`. -/
theorem cohomologyEquivNegHomology_homologyπ [s.OrdConnected] [t.OrdConnected] (hst : -s = t)
    {i k : ℕ} (hik : i + k = finrank ℝ E)
    (x : ((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).cycles i) :
    C.cohomologyEquivNegHomology hf hst hik
        (((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).homologyπ i x) =
      ((C.dual hf).complexOn t).homologyπ k
        (((C.dual hf).complexOn t).liftCycles
          (((C.complexOn s).linearYonedaObj R (ModuleCat.of R (ULift.{u} R))).iCycles i ≫
            ModuleCat.ofHom (C.cochainToNegChain hf hst i k))
          (k - 1) (by rcases k with _ | k <;> simp)
          (C.iCycles_comp_ofHom_cochainToNegChain_comp_d hf hst i k) x) := by
  rw [cohomologyEquivNegHomology, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom
    _ _ _ _ _ _ _ hik) x

end MorseBoundaryCoeffs

/-! ### The signed counts of trajectories of the opposite pseudo-gradient -/

section Signed

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (Module.finrank ℝ E))) {R : Type*} [CommRing R]

/-- **The signed counts of trajectories of `-X` are the dual coefficients.** On a manifold
oriented by `oM`, the boundary coefficients of `-f` given by the signed counts of trajectories of
the opposite pseudo-gradient `-X`, for the dual orientation data, are the coefficients dual to the
signed counts of trajectories of `X`. -/
theorem IsMorseSmale.signedMorseBoundaryCoeffs_dual (hMS : hX.IsMorseSmale)
    (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) :
    (hX.neg hf).signedMorseBoundaryCoeffs (𝔬.dual hX hf oM) hf.neg R
        ((hMS.signedMorseBoundary_dual_comp_signedMorseBoundary_dual_eq_zero_iff 𝔬 hf oM).2 hsq) =
      (hX.signedMorseBoundaryCoeffs 𝔬 hf R hsq).dual hf := by
  ext q p
  simp [hMS.signedMorseBoundaryCoeff_dual 𝔬 hf oM]

end IsAdaptedPseudoGradient

end Signed

end TauCeti
