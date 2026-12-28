/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.TraceAvoidance
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.ReducedTrace
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Algebra.Quaternion.MatrixSplitting
import TauCeti.Algebra.Quaternion.ProjectiveTorsion
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity

/-!
# Projective torsion at a quaternionic auxiliary level

Suppose the `n`-th power of a nonscalar quaternion `x` is a nonzero scalar and `n` is
nonzero in the base field. The two roots of the reduced characteristic polynomial have
ratio a nontrivial root of unity `ζ`. Thus the projective invariant
`trd(x)² / nrd(x) - 2` is the algebraic integer `ζ + ζ⁻¹`.

At a place of a number field avoiding cyclotomic traces, any integral matrix representative
of `x` with unit determinant has distinct characteristic roots after reduction. In particular,
it cannot have upper unipotent reduction. This holds for any local splitting and any nonzero
local scalar that gives such a representative.

This is the torsion obstruction in the auxiliary level condition of Emerton, Gee and Savitt,
*Lattices in the cohomology of Shimura curves*, §6.2, and Breuil, Herzig, Hu, Morra and
Schraen, *Gelfand–Kirillov dimension and mod p cohomology for GL2*, Remark 8.1.3(iii).
-/

public section

open NumberField IsDedekindDomain
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {K : Type*} [Field K] {a b c : K}

/-- Suppose a nonscalar quaternion has a nonzero scalar `n`-th power with `n` nonzero in
the base field. Its reduced trace squared divided by its reduced norm differs from four
by an algebraic integer which is a unit at every prime avoiding cyclotomic traces. -/
theorem exists_sub_four_notMem_of_pow_eq_algebraMap
    {x : ℍ[K,a,b,c]} {n : ℕ} {s : K}
    (hx : x ∉ (algebraMap K ℍ[K,a,b,c]).range) (hn : (n : K) ≠ 0) (hs : s ≠ 0)
    (hpow : x ^ n = algebraMap K _ s) :
    ∃ t : 𝓞 K, (t : K) = reducedTrace a b c x ^ 2 / normForm a b c x ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v.AvoidsCyclotomicTraces → t - 4 ∉ v.asIdeal := by
  obtain ⟨ζ, hζ, hne, he⟩ :=
    exists_pow_eq_one_of_pow_eq_algebraMap hx hn hs hpow
  have : NeZero (n : K) := ⟨hn⟩
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos_of_neZero_natCast K, hζ⟩
  obtain ⟨u, hu⟩ := hf.exists_integer_of_algebraMap_eq_add_inv he
  refine ⟨u + 2, ?_, fun v hv ↦ ?_⟩
  · rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_ofNat,
      ← RingOfIntegers.coe_eq_algebraMap, hu, sub_add_cancel]
  · rw [show u + 2 - 4 = u - 2 by ring]
    exact (v.avoidsCyclotomicTraces_iff.mp hv) hf hne (t := u) (by rw [hu, he])

variable [NumberField K]

open IsLocalRing

/-- **The auxiliary prime excludes projective torsion.** Suppose that under a local
splitting at `v`, the quaternion `x` is a nonzero scalar times an integral matrix `M` with
unit determinant and vanishing discriminant modulo `v`. If `v` avoids cyclotomic traces
and a positive power of `x` is a nonzero scalar, then `x` is a scalar.

The discriminant condition holds in particular for upper unipotent reduction, when
the residual trace is two and the residual determinant is one. -/
theorem mem_range_of_pow_eq_algebraMap_of_avoidsCyclotomicTraces
    {x : ℍ[K,a,b,c]} {n : ℕ} {s : Kˣ} (hn : 0 < n) (hpow : x ^ n = algebraMap K _ (s : K))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.AvoidsCyclotomicTraces)
    (e : ℍ[v.adicCompletion K,algebraMap K _ a,algebraMap K _ b,algebraMap K _ c]
      ≃ₐ[v.adicCompletion K] Matrix (Fin 2) (Fin 2) (v.adicCompletion K))
    (M : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers K)) (hM : IsUnit M.det)
    (r : (v.adicCompletion K)ˣ)
    (hx : e (TauCeti.QuaternionAlgebra.map a b c (algebraMap K _) rfl rfl rfl x) =
      (r : v.adicCompletion K) • M.map (algebraMap _ (v.adicCompletion K)))
    (hdisc : residue _ M.trace ^ 2 = 4 * residue _ M.det) :
    x ∈ (algebraMap K ℍ[K,a,b,c]).range := by
  by_contra h
  obtain ⟨t, ht, ht'⟩ :=
    exists_sub_four_notMem_of_pow_eq_algebraMap h (Nat.cast_ne_zero.mpr hn.ne') s.ne_zero hpow
  apply ht' v hv
  let R := v.adicCompletionIntegers K
  let f := algebraMap R (v.adicCompletion K)
  have htr := congrArg Matrix.trace hx
  rw [trace_apply_eq_reducedTrace_of_algEquiv_matrix, Matrix.trace_smul, smul_eq_mul,
    ← AddMonoidHom.map_trace] at htr
  have htr' : algebraMap K (v.adicCompletion K) (reducedTrace a b c x) = r.val * f M.trace := by
    simp only [reducedTrace_apply, map_add, map_mul, map_ofNat]
    simpa only [reducedTrace_apply, TauCeti.QuaternionAlgebra.re_map,
      TauCeti.QuaternionAlgebra.imI_map] using htr
  have hdet := congrArg Matrix.det hx
  rw [det_apply_eq_normForm_of_algEquiv_matrix, TauCeti.QuaternionAlgebra.normForm_map,
    Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have htmap : algebraMap R (v.adicCompletion K) (algebraMap (𝓞 K) R t) =
      algebraMap K (v.adicCompletion K) (reducedTrace a b c x ^ 2 / normForm a b c x) := by
    rw [← v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
      ← RingOfIntegers.coe_eq_algebraMap, ht]
  have he : algebraMap (𝓞 K) R t * M.det = M.trace ^ 2 := by
    apply (IsFractionRing.injective R (v.adicCompletion K))
    simp only [map_mul, htmap, map_div₀, map_pow, htr', hdet]
    have hd := (hM.map f).ne_zero
    rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ r.ne_zero), div_mul_cancel₀ _ hd]
  rw [← v.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K)]
  apply mul_right_cancel₀ ((residue_ne_zero_iff_isUnit M.det).mpr hM)
  rw [← map_mul, he, map_pow, hdisc, map_ofNat, map_ofNat]

end TauCeti.QuaternionAlgebra
