/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.UInvariant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Zero total signature and the Elman–Lam `u`-invariant

A quadratic form over a field `K` in which `2` is invertible has *zero total signature* when its
signature vanishes at every ordering of `K`. This file phrases the condition without choosing an
ordering or a diagonalisation: `QuadraticForm.HasZeroTotalSignature q` says that for every real
closed field `R` with a `K`-algebra structure, the base change `q_R` has a totally isotropic
subspace of half the dimension. By Sylvester's law over `R`, a nondegenerate form of signature `s`
and dimension `n` over `R` has maximal totally isotropic subspaces of dimension `(n - |s|) / 2`, so
for nondegenerate `q` this is the vanishing of the signature at every ordering of `K` (each
ordering being induced by a real closure). Over a nonreal field (one in which `-1` is a sum of
squares) there is no such `R`, and the condition holds for every form. The predicate is meant for
finite-dimensional `V`: when `V` is infinite-dimensional, `Module.finrank K V = 0` and the zero
subspace witnesses the condition, so every such form has zero total signature as a junk value.

The *Elman–Lam `u`-invariant* `TauCeti.elmanLamInvariant K ∈ ℕ∞` is the supremum of the
dimensions of anisotropic forms over `K` of zero total signature. For a nonreal field it is the
classical `u`-invariant `TauCeti.uInvariant K`; for a real field it discards the anisotropic
forms such as `n⟨1⟩` whose signature is nonzero somewhere, so that, for instance, it vanishes for
real closed fields although `TauCeti.uInvariant` is infinite there.

## Main definitions

* `QuadraticForm.HasZeroTotalSignature`: the base change of `q` to every real closed field over
  `K` has a totally isotropic subspace of half the dimension.
* `TauCeti.elmanLamInvariant`: the supremum of the dimensions of anisotropic quadratic forms of
  zero total signature.

## Main results

* `QuadraticForm.hasZeroTotalSignature_of_not_isSemireal`: over a nonreal field every form has
  zero total signature.
* `QuadraticForm.HasZeroTotalSignature.even_finrank`: over a real field a form of zero total
  signature has even dimension.
* `QuadraticForm.HasZeroTotalSignature.map_isometryEquiv`,
  `QuadraticMap.IsometryEquiv.hasZeroTotalSignature_iff` and
  `QuadraticMap.Equivalent.hasZeroTotalSignature_iff`: the condition is an isometry invariant.
* `QuadraticMap.IsTotallyIsotropic.hasZeroTotalSignature`: a form with a totally isotropic
  subspace of half its dimension (for instance a hyperbolic form) has zero total signature;
  `TauCeti.hasZeroTotalSignature_hyperbolicPlane` is the hyperbolic plane.
* `QuadraticForm.HasZeroTotalSignature.prod`: an orthogonal sum of forms of zero total signature
  has zero total signature.
* `QuadraticMap.Anisotropic.finrank_le_elmanLamInvariant`,
  `QuadraticForm.not_anisotropic_of_elmanLamInvariant_lt_finrank` and
  `TauCeti.elmanLamInvariant_le_natCast_iff`: `u(K) ≤ n` exactly when every form of zero total
  signature and dimension greater than `n` is isotropic.
* `TauCeti.elmanLamInvariant_le_uInvariant` and
  `TauCeti.elmanLamInvariant_eq_uInvariant_of_not_isSemireal`: comparison with the classical
  `u`-invariant, with equality for nonreal fields.
* `TauCeti.elmanLamInvariant_eq_zero_of_isRealClosed`: `u(R) = 0` for a real closed field `R`.

## References

* R. Elman and T. Y. Lam, *Quadratic forms and the u-invariant. I*, Math. Z. 131 (1973),
  283–304.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §36, p. 161.
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §0.5,
  p. 66.
-/

public section

open scoped TensorProduct

universe u v w

namespace QuadraticForm

variable {K : Type u} [Field K] [Invertible (2 : K)]
variable {V : Type v} [AddCommGroup V] [Module K V]

/-- A quadratic form `q` on a vector space `V` over a field `K` (with `2` invertible) has **zero
total signature** when, for every real closed field `R` with a `K`-algebra structure, the base
change `q_R` has a totally isotropic `R`-subspace of `R ⊗[K] V` of half the dimension of `V`.
For finite-dimensional nondegenerate `q` this says that the signature of `q` vanishes at every
ordering of `K`; for nonreal `K` it holds for every form. For infinite-dimensional `V` it holds
for every form as a junk value, since then `Module.finrank K V = 0` and `W = ⊥` qualifies. -/
def HasZeroTotalSignature (q : QuadraticForm K V) : Prop :=
  ∀ (R : Type u) [Field R] [IsRealClosed R] [Algebra K R],
    ∃ W : Submodule R (R ⊗[K] V), 2 * Module.finrank R W = Module.finrank K V ∧
      (q.baseChange R).IsTotallyIsotropic W

variable {q : QuadraticForm K V}

/-- Unfolds `QuadraticForm.HasZeroTotalSignature`. -/
theorem hasZeroTotalSignature_iff :
    q.HasZeroTotalSignature ↔ ∀ (R : Type u) [Field R] [IsRealClosed R] [Algebra K R],
      ∃ W : Submodule R (R ⊗[K] V), 2 * Module.finrank R W = Module.finrank K V ∧
        (q.baseChange R).IsTotallyIsotropic W :=
  Iff.rfl

/-- Over a nonreal field, in which `-1` is a sum of squares, there is no real closed field over
`K`, so every quadratic form has zero total signature. -/
theorem hasZeroTotalSignature_of_not_isSemireal (hK : ¬ IsSemireal K) (q : QuadraticForm K V) :
    q.HasZeroTotalSignature :=
  fun R _ _ _ ↦ absurd (IsSemireal.of_ringHom (algebraMap K R)) hK

/-- Over a real field, a quadratic form of zero total signature has even dimension: some real
closed field lies over `K`, and there the base change has a subspace of half the dimension. -/
theorem HasZeroTotalSignature.even_finrank [IsSemireal K] (hq : q.HasZeroTotalSignature) :
    Even (Module.finrank K V) := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨R, _, _, -, _, ι, -, -⟩ := TauCeti.RealClosure.exists_realClosure K
  let := ι.toAlgebra
  obtain ⟨W, hW, -⟩ := hq R
  exact ⟨Module.finrank R W, by omega⟩

variable {V' : Type w} [AddCommGroup V'] [Module K V']

/-- The image of a form of zero total signature under an isometric equivalence has zero total
signature. -/
theorem HasZeroTotalSignature.map_isometryEquiv {q' : QuadraticForm K V'}
    (hq : q.HasZeroTotalSignature) (e : q.IsometryEquiv q') :
    q'.HasZeroTotalSignature := fun R _ _ _ ↦ by
  obtain ⟨W, hW, hiso⟩ := hq R
  refine ⟨W.map (e.baseChange R).toLinearEquiv.toLinearMap, ?_, hiso.map_isometryEquiv _⟩
  rw [LinearEquiv.finrank_map_eq, hW, e.toLinearEquiv.finrank_eq]

/-- Having zero total signature is invariant under isometric equivalence. -/
theorem _root_.QuadraticMap.IsometryEquiv.hasZeroTotalSignature_iff
    {q' : QuadraticForm K V'} (e : q.IsometryEquiv q') :
    q.HasZeroTotalSignature ↔ q'.HasZeroTotalSignature :=
  ⟨(·.map_isometryEquiv e), (·.map_isometryEquiv e.symm)⟩

/-- Having zero total signature is invariant under isometry. -/
theorem _root_.QuadraticMap.Equivalent.hasZeroTotalSignature_iff {q' : QuadraticForm K V'}
    (h : q.Equivalent q') : q.HasZeroTotalSignature ↔ q'.HasZeroTotalSignature :=
  h.some.hasZeroTotalSignature_iff

/-- A quadratic form with a totally isotropic subspace of half its dimension, such as a
hyperbolic form, has zero total signature: the subspace stays totally isotropic, of the same
dimension, over every real closed field. -/
theorem _root_.QuadraticMap.IsTotallyIsotropic.hasZeroTotalSignature {W : Submodule K V}
    (hW : q.IsTotallyIsotropic W) (hdim : 2 * Module.finrank K W = Module.finrank K V) :
    q.HasZeroTotalSignature :=
  fun R _ _ _ ↦ ⟨W.baseChange R,
    by rwa [W.finrank_baseChange_of_isComplemented (exists_isCompl W)], hW.baseChange⟩

/-- An orthogonal sum of forms of zero total signature has zero total signature: over each real
closed field, the product of the two half-dimensional totally isotropic subspaces is one for the
sum. -/
theorem HasZeroTotalSignature.prod {q' : QuadraticForm K V'} (hq : q.HasZeroTotalSignature)
    (hq' : q'.HasZeroTotalSignature) : HasZeroTotalSignature (q.prod q') := fun R _ _ _ ↦ by
  by_cases hfin : Module.Finite K (V × V')
  · have : Module.Finite K V := .of_surjective (LinearMap.fst K V V') LinearMap.fst_surjective
    have : Module.Finite K V' := .of_surjective (LinearMap.snd K V V') LinearMap.snd_surjective
    obtain ⟨W, hW, hiso⟩ := hq R
    obtain ⟨W', hW', hiso'⟩ := hq' R
    -- Instance search fails to apply `TensorProduct.addCommGroup` to `R ⊗[K] V` here, so it
    -- does not find `Module.Free.of_divisionRing` for `W` and `W'` on its own.
    have := Module.Free.of_divisionRing R W
    have := Module.Free.of_divisionRing R W'
    have hiso'' : ((q.baseChange R).prod (q'.baseChange R)).IsTotallyIsotropic (W.prod W') :=
      QuadraticMap.isTotallyIsotropic_iff.mpr fun v hv ↦ by
        simp [hiso.apply_eq_zero (Submodule.mem_prod.mp hv).1,
          hiso'.apply_eq_zero (Submodule.mem_prod.mp hv).2]
    refine ⟨_, ?_, hiso''.map_isometryEquiv (baseChangeProd q q').symm⟩
    rw [LinearEquiv.finrank_map_eq, ← W.range_subtype, ← W'.range_subtype,
      ← LinearMap.range_prodMap, LinearMap.finrank_range_of_inj
        (W.injective_subtype.prodMap W'.injective_subtype), Module.finrank_prod,
      Module.finrank_prod, mul_add, hW, hW']
  · exact ⟨⊥, by simp [Module.finrank_of_not_finite hfin], QuadraticMap.isTotallyIsotropic_bot⟩

end QuadraticForm

namespace TauCeti

open _root_.QuadraticMap QuadraticForm

/-- The hyperbolic plane `⟨1, -1⟩` has zero total signature: the line spanned by `(1, 1)` is
totally isotropic. -/
@[simp]
theorem hasZeroTotalSignature_hyperbolicPlane (K : Type u) [Field K] [Invertible (2 : K)] :
    (hyperbolicPlane K).HasZeroTotalSignature := by
  have h : (![1, 1] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine IsTotallyIsotropic.hasZeroTotalSignature (W := K ∙ ![1, 1]) ?_ ?_
  · simp [isTotallyIsotropic_span_singleton_iff]
  · rw [finrank_span_singleton h, Module.finrank_fin_fun]

/-- The **Elman–Lam `u`-invariant** `u(K) ∈ ℕ∞` of a field `K` with `2` invertible: the supremum
of the dimensions `n` of anisotropic quadratic forms on `Fin n → K` of zero total signature. -/
noncomputable def elmanLamInvariant (K : Type u) [Field K] [Invertible (2 : K)] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ Q : QuadraticForm K (Fin n → K), Q.Anisotropic ∧ Q.HasZeroTotalSignature),
    (n : ℕ∞)

/-- Explicit `iSup` formula for `TauCeti.elmanLamInvariant`. -/
theorem elmanLamInvariant_def (K : Type u) [Field K] [Invertible (2 : K)] :
    elmanLamInvariant K = ⨆ (n : ℕ) (_ : ∃ Q : QuadraticForm K (Fin n → K),
      Q.Anisotropic ∧ Q.HasZeroTotalSignature), (n : ℕ∞) :=
  (rfl)

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- Upper-bound characterization of `TauCeti.elmanLamInvariant`. -/
theorem elmanLamInvariant_le_iff {c : ℕ∞} :
    elmanLamInvariant K ≤ c ↔ ∀ (n : ℕ) (Q : QuadraticForm K (Fin n → K)),
      Q.Anisotropic → Q.HasZeroTotalSignature → (n : ℕ∞) ≤ c := by
  simp [elmanLamInvariant_def]

/-- Every anisotropic quadratic form of zero total signature on a `K`-vector space `V` (in any
universe) has `Module.finrank K V ≤ elmanLamInvariant K`. -/
theorem _root_.QuadraticMap.Anisotropic.finrank_le_elmanLamInvariant {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : Q.Anisotropic)
    (hQ' : Q.HasZeroTotalSignature) : (Module.finrank K V : ℕ∞) ≤ elmanLamInvariant K := by
  by_cases hV : Module.Finite K V
  · let e := Q.isometryEquivBasisRepr (Module.finBasis K V)
    refine le_iSup₂_of_le (Module.finrank K V) ⟨_, ?_, e.hasZeroTotalSignature_iff.mp hQ'⟩ le_rfl
    exact hQ.comp _ (Module.finBasis K V).equivFun.symm.injective
  · rw [Module.finrank_of_not_finite hV, Nat.cast_zero]
    exact zero_le

/-- A quadratic form of zero total signature whose dimension exceeds `elmanLamInvariant K` is
isotropic. -/
theorem _root_.QuadraticForm.not_anisotropic_of_elmanLamInvariant_lt_finrank {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : Q.HasZeroTotalSignature)
    (h : elmanLamInvariant K < Module.finrank K V) : ¬ Q.Anisotropic :=
  fun hQ' ↦ not_le_of_gt h (hQ'.finrank_le_elmanLamInvariant hQ)

/-- `u(K) ≤ n` exactly when every quadratic form of zero total signature and dimension greater
than `n` is isotropic. Unlike for `TauCeti.uInvariant_le_natCast_iff`, it does not suffice to test
dimension `n + 1`: a subform of a form of zero total signature need not have zero total
signature. -/
theorem elmanLamInvariant_le_natCast_iff {n : ℕ} :
    elmanLamInvariant K ≤ n ↔ ∀ (m : ℕ) (Q : QuadraticForm K (Fin m → K)), n < m →
      Q.HasZeroTotalSignature → ¬ Q.Anisotropic := by
  refine ⟨fun h m Q hm hQ ↦ Q.not_anisotropic_of_elmanLamInvariant_lt_finrank hQ ?_,
    fun h ↦ elmanLamInvariant_le_iff.mpr fun m Q hQ hQ' ↦ ?_⟩
  · rw [Module.finrank_fin_fun]
    exact h.trans_lt (Nat.cast_lt.mpr hm)
  · by_contra hlt
    exact h m Q (by exact_mod_cast not_le.mp hlt) hQ' hQ

/-- The Elman–Lam `u`-invariant is at most the classical `u`-invariant, which counts every
anisotropic form. -/
theorem elmanLamInvariant_le_uInvariant : elmanLamInvariant K ≤ uInvariant K :=
  elmanLamInvariant_le_iff.mpr fun _ _ hQ _ ↦ le_uInvariant_of_anisotropic_fin hQ

/-- Over a nonreal field the Elman–Lam `u`-invariant is the classical `u`-invariant, since every
form has zero total signature. -/
theorem elmanLamInvariant_eq_uInvariant_of_not_isSemireal (hK : ¬ IsSemireal K) :
    elmanLamInvariant K = uInvariant K :=
  le_antisymm elmanLamInvariant_le_uInvariant <| uInvariant_le_iff.mpr fun _ Q hQ ↦ by
    simpa using hQ.finrank_le_elmanLamInvariant (hasZeroTotalSignature_of_not_isSemireal hK Q)

/-- The Elman–Lam `u`-invariant of a real closed field is `0`: over the field itself, an
anisotropic form has no nonzero totally isotropic subspace, so zero total signature forces
dimension `0`. -/
@[simp]
theorem elmanLamInvariant_eq_zero_of_isRealClosed [IsRealClosed K] : elmanLamInvariant K = 0 := by
  refine nonpos_iff_eq_zero.mp (elmanLamInvariant_le_iff.mpr fun n Q hQ hQ' ↦ ?_)
  obtain ⟨W, hW, hiso⟩ := hQ' K
  have hQK : (Q.baseChange K).Anisotropic := by
    have h : Q.baseChange K = Q.comp (TensorProduct.lid K (Fin n → K)).toLinearMap :=
      baseChange_ext fun _ ↦ by simp
    exact h ▸ hQ.comp _ (TensorProduct.lid K _).injective
  have hbot : W = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot K).mpr (hQK v (hiso.apply_eq_zero hv))
  rw [hbot, finrank_bot, Module.finrank_fin_fun] at hW
  simp [← hW]

end TauCeti
