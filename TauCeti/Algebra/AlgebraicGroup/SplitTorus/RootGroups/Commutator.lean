/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Commutator
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
import TauCeti.LinearAlgebra.RootSystem.Finite.LinearIndependent

/-!
# The Chevalley commutator formula

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
over a commutative ring `R`, and let `α_i` and `α_j` be linearly independent roots. This file proves
the commutator formula

`⁅x_i(a), x_j(b)⁆ = ∏ x_k(c_k a ^ m_k b ^ n_k)`,

where the product runs over the roots `α_k` of the form `m_k α_i + n_k α_j` with `m_k, n_k ≥ 1`, in
any chosen order, and the constants `c_k` lie in `R`. The constants are unique. If
`α_k = α_i + α_j`, then `c_k` is a structure constant of the Lie algebra: `⁅X_i, X_j⁆ = c_k X_k`.

In a reduced root datum two roots are linearly independent if `α_i ≠ ±α_j`, by
`RootPairing.IsReduced.linearIndependent`.

The formula uses only the defining properties of a system of root groups. The base ring is
arbitrary, and the group need not be smooth, connected or constructed from a Lie algebra; the
cotangent space at the identity has to be projective. Some cocharacter `ψ` of `T` is positive on
`α_i` and `α_j`. The commutator of the two universal elements `x_i(X_0)` and `x_j(X_1)` is a point
of the unipotent subgroup `U(ψ)` with values in `R[X_0, X_1]`, so it is an ordered product of root
group elements in a unique way. Conjugation by `T` shows that the coordinate at `α_k` has weight
`α_k`, so it is a multiple of a single monomial, and the coordinates vanish for `X_0 = 0` and for
`X_1 = 0`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_commutatorElement_rootPoints_X_eq`: the
  commutator formula for the universal elements, with unique constants.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_commutatorElement_rootPoints_eq`: the commutator
  formula for all elements of all commutative `R`-algebras.
* `TauCeti.SplitMaximalTorus.RootGroups.lie_rootVector_eq_sum`: the constants and `Lie G`.
* `TauCeti.SplitMaximalTorus.RootGroups.commutatorElement_rootPoints_mem`: a subgroup containing the
  factors of the formula contains the commutator.
* `TauCeti.SplitMaximalTorus.RootGroups.commute_rootPoints`: root groups which commute.
* `TauCeti.SplitMaximalTorus.RootGroups.commutator_map_rootPoints_le`: commutators of root groups
  filtered by submodules.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.5.
* B. Conrad, *Reductive group schemes*, §5.1.
-/

public section

open MvPolynomial WithConv TrivSqZeroExt
open TauCeti.AdditiveGroup TauCeti.Cocharacter TauCeti.ComoduleAlgebra TauCeti.HopfAlgebra
open scoped TensorProduct commutatorElement

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {A : Type*} [CommRing A] [Algebra R A] {i j : ι} {N : ℕ} {e : Fin N → ι}

/-- **The commutator formula can be checked on the universal elements.** If the formula holds for
the two variables of `R[X_0, X_1]`, then it holds for all elements `a` and `b` of all commutative
`R`-algebras, with the same constants. -/
theorem commutatorElement_rootPoints_eq_of_X {m n : Fin N → ℕ} {c : Fin N → R}
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
      D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k))
    (a b : A) :
    ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ =
      D.rootProd e fun k ↦ c k • (a ^ m k * b ^ n k) := by
  have := congrArg (AlgHom.mapValue (aeval ![a, b])) h
  simpa only [map_commutatorElement, mapValue_rootPoints, mapValue_rootProd, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_def, map_smul, map_mul, map_pow]
    using this

/-- **The constants of the terms `x_k(a b)` are structure constants of the Lie algebra.** If the
commutator formula holds with constants `c_k` and positive exponents, then `⁅X_i, X_j⁆` is the sum
of the vectors `c_k X_k` over the factors with both exponents `1`. If `α_i` and `α_j` are linearly
independent, this is the factor with `α_k = α_i + α_j`, if this is a root. -/
theorem lie_rootVector_eq_sum {m n : Fin N → ℕ} {c : Fin N → R} (hm : ∀ k, m k ≠ 0)
    (hn : ∀ k, n k ≠ 0)
    (h : ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
      D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k)) :
    ⁅D.rootVector i, D.rootVector j⁆ =
      ∑ k, if m k = 1 ∧ n k = 1 then c k • D.rootVector (e k) else 0 := by
  have hv (j : ι) (a : R) : D.rootPoints j (.ofAdd (TrivSqZeroExt.inr a : DualNumber R)) =
      (a • D.rootVector j).dualNumberPoint := by
    rw [rootVector_def]
    exact D.rootPoints_inr j a
  have hv₁ (j : ι) := hv j 1
  simp only [one_smul] at hv₁
  refine (Derivation.eq_lie_iff_commutatorElement_dualNumberPoint.mpr ?_).symm
  simp only [← hv₁, mapValue_rootPoints]
  rw [D.commutatorElement_rootPoints_eq_of_X h]
  clear h
  induction N with
  | zero =>
    rw [Fin.sum_univ_zero, Derivation.dualNumberPoint_zero, map_one, rootProd_def, List.ofFn_zero,
      List.prod_nil]
  | succ N ih =>
    rw [Fin.sum_univ_succ, Derivation.dualNumberPoint_add, map_mul, rootProd_succ,
      ih (fun k ↦ hm k.succ) fun k ↦ hn k.succ]
    congr 1
    split_ifs with h₁
    · rw [← hv, mapValue_rootPoints, h₁.1, h₁.2, pow_one, pow_one]
      congr 2
      ext <;> simp
    · -- One of the exponents is at least `2`, and both infinitesimals have square zero.
      have hmn : 2 ≤ m 0 ∨ 2 ≤ n 0 := by
        have := hm 0
        have := hn 0
        lia
      rw [Derivation.dualNumberPoint_zero, map_one]
      obtain hm | hn := hmn
      · rw [pow_eq_zero_of_le hm (by rw [← map_pow, sq, inr_mul_inr, map_zero]), zero_mul,
          smul_zero, ofAdd_zero, map_one]
      · rw [pow_eq_zero_of_le hn (by rw [← map_pow, sq, inr_mul_inr, map_zero]), mul_zero,
          smul_zero, ofAdd_zero, map_one]

section Coordinates

variable {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  {a : Fin N → MvPolynomial (Fin 2) R}

/-- **The root coordinates of the universal commutator are weight vectors.** Every monomial
`X_0 ^ s_0 X_1 ^ s_1` in the coordinate at `α_k` satisfies `α_k = s_0 α_i + s_1 α_j`. -/
private theorem root_eq_of_coeff_ne_zero (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    (ha : D.rootProd e a = ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
      D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆)
    {k : Fin N} {s : Fin 2 →₀ ℕ} (hs : (a k).coeff s ≠ 0) :
    P.root (e k) = s 0 • P.root i + s 1 • P.root j := by
  let w : Fin 2 → Multiplicative (ULift.{u} (Fin r) →₀ ℤ) := ![.ofAdd (P.root i), .ofAdd (P.root j)]
  let t := toConv (Algebra.TensorProduct.includeRight : MonoidAlgebra R
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] MvPolynomial (Fin 2) R ⊗[R] _)
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ⊗[R]
    MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) := Algebra.TensorProduct.includeLeft
  -- Conjugation by the universal point `t` of `T` is the coaction on the variables.
  have hX (q : Fin 2) (i' : ι) (h : w q = .ofAdd (P.root i')) :
      MulAut.conj (T.coordinateMap.hom.mapDomain t)
          (AlgHom.mapValue φ (D.rootPoints i' (.ofAdd (X q)))) =
        AlgHom.mapValue (mvPolynomialWeightCoact w) (D.rootPoints i' (.ofAdd (X q))) := by
    rw [MulAut.conj_apply, mapValue_rootPoints, mapValue_rootPoints, mapDomain_mul_rootPoints,
      mvPolynomialWeightCoact_X, h, ofConv_toConv, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one]
    exact mul_inv_cancel_right (D.rootPoints i' _) (T.coordinateMap.hom.mapDomain t)
  have hp : MulAut.conj (T.coordinateMap.hom.mapDomain t) (AlgHom.mapValue φ (D.rootProd e a)) =
      AlgHom.mapValue (mvPolynomialWeightCoact w) (D.rootProd e a) := by
    rw [ha, map_commutatorElement, map_commutatorElement, map_commutatorElement, hX 0 i rfl,
      hX 1 j rfl]
  rw [MulAut.conj_apply, mapValue_rootProd, mapValue_rootProd, mapDomain_mul_rootProd] at hp
  replace hp := (mul_inv_cancel_right (D.rootProd e _) (T.coordinateMap.hom.mapDomain t)).symm.trans
    hp
  have hk := congrFun (D.rootProd_injective he hpos hp) k
  have hw := (mvPolynomialWeightCoact_eq_tmul_single_iff w (p := a k)
    (g := .ofAdd (P.root (e k)))).mp (by simpa [φ, t] using hk.symm) hs
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, w, eq_comm] using
    congrArg (fun x ↦ x.toMul.toAdd) hw

/-- **The root coordinates of the universal commutator are multiples of monomials** in which both
variables occur. -/
private theorem eq_zero_or_exists_eq_smul (hli : LinearIndependent ℤ ![P.root i, P.root j])
    (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    (ha : D.rootProd e a = ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
      D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆)
    (k : Fin N) :
    a k = 0 ∨ ∃ (m n : ℕ) (c : R), m ≠ 0 ∧ n ≠ 0 ∧
      P.root (e k) = m • P.root i + n • P.root j ∧ a k = c • (X 0 ^ m * X 1 ^ n) := by
  refine or_iff_not_imp_left.mpr fun h₀ ↦ ?_
  obtain ⟨s, hs⟩ := ne_zero_iff.mp h₀
  have hsk := D.root_eq_of_coeff_ne_zero he hpos ha hs
  have hak : a k = (a k).coeff s • (X 0 ^ s 0 * X 1 ^ s 1) := by
    have hX : (X 0 ^ s 0 * X 1 ^ s 1 : MvPolynomial (Fin 2) R) = monomial s 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
        Fin.prod_univ_two]
    classical
    ext s'
    rw [hX, smul_monomial, smul_eq_mul, mul_one, coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra hs'
      obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp hli ((s 0 : ℤ) - s' 0) (s 1 - s' 1) (by
        have := hsk.symm.trans (D.root_eq_of_coeff_ne_zero he hpos ha hs')
        simp only [sub_smul, natCast_zsmul]
        rw [← sub_eq_zero] at this
        rw [← this]
        abel)
      exact h (Finsupp.ext (Fin.forall_fin_two.mpr ⟨by lia, by lia⟩))
  -- The commutator is trivial if one of the two elements is.
  have hz (x y : MvPolynomial (Fin 2) R) (hxy : x = 0 ∨ y = 0) :
      (a k).coeff s • (x ^ s 0 * y ^ s 1) = 0 := by
    have h := congrArg (AlgHom.mapValue (aeval ![x, y])) ha
    have h₁ : D.rootProd e (aeval ![x, y] ∘ a) = D.rootProd e 0 := by
      rw [rootProd_zero, ← mapValue_rootProd, h, map_commutatorElement, mapValue_rootPoints,
        mapValue_rootPoints, aeval_X, aeval_X]
      obtain rfl | rfl := hxy <;> simp
    have h₂ := congrFun (D.rootProd_injective he hpos h₁) k
    rw [Function.comp_apply, hak] at h₂
    simpa using h₂
  refine ⟨s 0, s 1, (a k).coeff s, fun h ↦ hs ?_, fun h ↦ hs ?_, hsk, hak⟩
  · simpa [h, X_pow_eq_monomial, smul_monomial] using hz 0 (X 1) (.inl rfl)
  · simpa [h, X_pow_eq_monomial, smul_monomial] using hz (X 0) 0 (.inr rfl)

end Coordinates

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The commutator formula over a nonzero ring, without the uniqueness of the constants. -/
private theorem exists_commutatorElement_rootPoints_X_eq [Nontrivial R]
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (he : Function.Injective e) {m n : Fin N → ℕ}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hi : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ)
    (hj : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ) :
    ∃ c : Fin N → R,
      ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
        D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k) := by
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  -- Extend `e` to a list of all roots which are positive on `ψ`.
  let S : Set ι := {k | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root k)) ψ}
  obtain ⟨M, f, hf, hfS⟩ := (Set.toFinite (S \ Set.range e)).fin_param
  have hf' (k : Fin M) : f k ∈ S \ Set.range e := hfS ▸ Set.mem_range_self k
  have hinj : Function.Injective (Fin.append e f) :=
    Fin.append_injective_iff.mpr ⟨he, hf, fun k l h ↦ (hf' l).2 ⟨k, h⟩⟩
  have hpos' : ∀ k, Fin.append e f k ∈ S := Fin.addCases
    (fun k ↦ by rw [Fin.append_left]; exact hpos k)
    (fun k ↦ by rw [Fin.append_right]; exact (hf' k).1)
  have hbij : Set.BijOn (Fin.append e f) .univ S := by
    refine ⟨fun k _ ↦ hpos' k, hinj.injOn, fun k hk ↦ ?_⟩
    by_cases hke : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hke
      exact ⟨Fin.castAdd M l, Set.mem_univ _, Fin.append_left ..⟩
    · obtain ⟨l, rfl⟩ : k ∈ Set.range f := hfS ▸ ⟨hk, hke⟩
      exact ⟨Fin.natAdd N l, Set.mem_univ _, Fin.append_right ..⟩
  have hU (i : ι) (hi : i ∈ S) (x : MvPolynomial (Fin 2) R) :
      D.rootPoints i (.ofAdd x) ∈ unipotent _ (T.coordinateMap.hom.cocharacter ψ) := by
    simpa [rootProd_def] using D.rootProd_mem_unipotent (e := fun _ : Fin 1 ↦ i) (fun _ ↦ hi)
      fun _ ↦ x
  have h₀ := hU i hi (X 0)
  have h₁ := hU j hj (X 1)
  obtain ⟨a, ha⟩ := (D.mem_unipotent_iff_exists_rootProd hbij).mp
    (mul_mem (mul_mem (mul_mem h₀ h₁) (inv_mem h₀)) (inv_mem h₁))
  have key := D.eq_zero_or_exists_eq_smul hli hinj hpos' ha
  have hc (k : Fin N) : ∃ c : R, a (Fin.castAdd M k) = c • (X 0 ^ m k * X 1 ^ n k) := by
    obtain h | ⟨m', n', c, -, -, hk, h⟩ := key (Fin.castAdd M k)
    · exact ⟨0, by rw [h, zero_smul]⟩
    · rw [Fin.append_left, hroot] at hk
      obtain ⟨hm, hn⟩ := hli.eq_of_pair (s := m k) (t := n k) (s' := m') (t' := n')
        (by simpa only [natCast_zsmul] using hk)
      exact ⟨c, by rw [h, Nat.cast_injective hm, Nat.cast_injective hn]⟩
  choose c hc using hc
  refine ⟨c, ha.symm.trans ?_⟩
  have ha' : a = Fin.append (fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k)) 0 := by
    refine funext <| Fin.addCases (fun k ↦ by rw [hc, Fin.append_left]) fun k ↦ ?_
    rw [Fin.append_right, Pi.zero_apply]
    refine (key _).resolve_right fun ⟨m', n', _, hm, hn, hk, _⟩ ↦ (hf' k).2 ?_
    exact hmem _ m' n' hm hn (by rwa [Fin.append_right] at hk)
  rw [ha', rootProd_append, rootProd_zero, mul_one]

/-- **The Chevalley commutator formula for the universal elements.** Let `α_i` and `α_j` be linearly
independent roots, and let `e` list all roots of the form `α_{e k} = m_k α_i + n_k α_j` with
`m_k, n_k ≥ 1`, each once and in any order. Then there are unique constants `c_k` in the base ring
`R` such that

`⁅x_i(X_0), x_j(X_1)⁆ = ∏ x_{e k}(c_k X_0 ^ m_k X_1 ^ n_k)`

in the group of points of `G` with values in `R[X_0, X_1]`. The constants depend on the order. The
list may also contain `α_i` and `α_j`, with the constant `0`. By
`commutatorElement_rootPoints_eq_of_X` the formula holds with the same constants for all elements
of all commutative `R`-algebras. -/
theorem existsUnique_commutatorElement_rootPoints_X_eq
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (he : Function.Injective e) {m n : Fin N → ℕ}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e) :
    ∃! c : Fin N → R,
      ⁅D.rootPoints i (.ofAdd (X 0 : MvPolynomial (Fin 2) R)),
        D.rootPoints j (.ofAdd (X 1 : MvPolynomial (Fin 2) R))⁆ =
        D.rootProd e fun k ↦ c k • (X 0 ^ m k * X 1 ^ n k) := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · -- Over the zero ring the group of points is trivial.
    exact ⟨0, ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _),
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  obtain ⟨f, hi, hj⟩ := P.exists_dual_pos_of_linearIndependent hli
  let ψ := AddMonoidHom.toMultiplicative f.toAddMonoidHom
  have hψ (x) : DiagonalizableGroup.pairing (.ofAdd x) ψ = f x :=
    DiagonalizableGroup.pairing_def _ _
  have hpos (k) : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ := by
    -- A root is not zero, so one of the two coefficients is positive.
    have hmn : 0 < m k ∨ 0 < n k := by
      by_contra! h
      exact P.ne_zero (e k) (by simp [hroot, Nat.le_zero.mp h.1, Nat.le_zero.mp h.2])
    rw [hψ, hroot, map_add, map_nsmul, map_nsmul]
    obtain h | h := hmn <;> positivity
  obtain ⟨c, hc⟩ := D.exists_commutatorElement_rootPoints_X_eq hli he hroot hmem
    (by rwa [hψ]) (by rwa [hψ]) hpos
  refine ⟨c, hc, fun c' hc' ↦ funext fun k ↦ ?_⟩
  have h := congrFun (D.rootProd_injective he hpos (hc'.symm.trans hc)) k
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, smul_monomial, smul_monomial,
    one_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h' := congrArg (·.coeff (Finsupp.single 0 (m k) + Finsupp.single 1 (n k))) h
  classical
  beta_reduce at h'
  rwa [coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_left rfl] at h'

/-- **The Chevalley commutator formula.** Let `α_i` and `α_j` be linearly independent roots, and let
`e` list all roots of the form `α_{e k} = m_k α_i + n_k α_j` with `m_k, n_k ≥ 1`, each once and in
any order.
Then there are constants `c_k` in the base ring `R` such that

`⁅x_i(a), x_j(b)⁆ = ∏ x_{e k}(c_k a ^ m_k b ^ n_k)`

for all `a` and `b` in all commutative `R`-algebras. By
`existsUnique_commutatorElement_rootPoints_X_eq` the constants are unique. -/
theorem exists_commutatorElement_rootPoints_eq
    (hli : LinearIndependent ℤ ![P.root i, P.root j]) (he : Function.Injective e) {m n : Fin N → ℕ}
    (hroot : ∀ k, P.root (e k) = m k • P.root i + n k • P.root j)
    (hmem : ∀ k (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      k ∈ Set.range e) :
    ∃ c : Fin N → R, ∀ (A : Type*) [CommRing A] [Algebra R A] (a b : A),
      ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ =
        D.rootProd e fun k ↦ c k • (a ^ m k * b ^ n k) :=
  (D.existsUnique_commutatorElement_rootPoints_X_eq hli he hroot hmem).exists.imp
    fun _ hc _ _ _ ↦ D.commutatorElement_rootPoints_eq_of_X hc

/-- **The commutator of `x_i(a)` and `x_j(b)` lies in every subgroup which contains the elements
`x_k(c a ^ m b ^ n)`** for `m, n ≥ 1`, `α_k = m α_i + n α_j` and `c` in the base ring. -/
theorem commutatorElement_rootPoints_mem (hli : LinearIndependent ℤ ![P.root i, P.root j])
    {U : Subgroup (WithConv (H →ₐ[R] A))} {a b : A}
    (hU : ∀ (k : ι) (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k = m • P.root i + n • P.root j →
      ∀ c : R, D.rootPoints k (.ofAdd (c • (a ^ m * b ^ n))) ∈ U) :
    ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ ∈ U := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · -- Over the zero ring the group of points is trivial.
    have : Subsingleton A := Module.subsingleton R A
    rw [show ⁅D.rootPoints i (.ofAdd a), D.rootPoints j (.ofAdd b)⁆ = 1 from
      ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)]
    exact one_mem U
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  obtain ⟨N, e, he, heS⟩ := (Set.toFinite {k | ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧
    P.root k = m • P.root i + n • P.root j}).fin_param
  have hk (k : Fin N) : ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ P.root (e k) = m • P.root i + n • P.root j :=
    heS.subset (Set.mem_range_self k)
  choose m n hm hn hroot using hk
  obtain ⟨c, hc⟩ := D.exists_commutatorElement_rootPoints_eq hli he hroot
    fun k m n hm hn h ↦ heS.superset ⟨m, n, hm, hn, h⟩
  rw [hc, rootProd_def]
  exact Subgroup.list_prod_mem _ <| List.forall_mem_ofFn_iff.mpr fun k ↦
    hU _ _ _ (hm k) (hn k) (hroot k) _

/-- **Root groups commute if no `m α_i + n α_j` with `m, n ≥ 1` is a root.** -/
theorem commute_rootPoints (hli : LinearIndependent ℤ ![P.root i, P.root j])
    (hk : ∀ (k : ι) (m n : ℕ), m ≠ 0 → n ≠ 0 → P.root k ≠ m • P.root i + n • P.root j)
    (a b : A) : Commute (D.rootPoints i (.ofAdd a)) (D.rootPoints j (.ofAdd b)) := by
  rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot]
  exact D.commutatorElement_rootPoints_mem hli fun k m n hm hn h ↦ absurd h (hk k m n hm hn)

/-- **Commutators of filtered root groups.** For `R`-submodules `M` and `N` of `A`, for instance
fractional ideals, the commutator of `x_i(M)` and `x_j(N)` lies in the subgroup generated by the
groups `x_k(M ^ m N ^ n)` with `m, n ≥ 1` and `α_k = m α_i + n α_j`. -/
theorem commutator_map_rootPoints_le (hli : LinearIndependent ℤ ![P.root i, P.root j])
    (M N : Submodule R A) :
    ⁅M.toAddSubgroup.toSubgroup.map (D.rootPoints i),
        N.toAddSubgroup.toSubgroup.map (D.rootPoints j)⁆ ≤
      ⨆ (q : ι × ℕ × ℕ) (_ : q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧
          P.root q.1 = q.2.1 • P.root i + q.2.2 • P.root j),
        (M ^ q.2.1 * N ^ q.2.2).toAddSubgroup.toSubgroup.map (D.rootPoints q.1) := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  replace ha : a.toAdd ∈ M := ha
  replace hb : b.toAdd ∈ N := hb
  refine D.commutatorElement_rootPoints_mem (a := a.toAdd) (b := b.toAdd) hli
    fun k m n hm hn h c ↦ ?_
  refine Subgroup.mem_iSup_of_mem (k, m, n) (Subgroup.mem_iSup_of_mem ⟨hm, hn, h⟩ ?_)
  exact Subgroup.mem_map_of_mem _ (Submodule.smul_mem _ c
    (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ ha m) (Submodule.pow_mem_pow _ hb n)))

/-- **Commutators of root groups.** The commutator of `x_i(A)` and `x_j(A)` lies in the subgroup
generated by the root groups `x_k(A)` with `α_k = m α_i + n α_j` for some `m, n ≥ 1`. -/
theorem commutator_range_rootPoints_le (hli : LinearIndependent ℤ ![P.root i, P.root j]) :
    ⁅(D.rootPoints (A := A) i).range, (D.rootPoints (A := A) j).range⁆ ≤
      ⨆ (k : ι) (_ : ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ P.root k = m • P.root i + n • P.root j),
        (D.rootPoints k).range := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact D.commutatorElement_rootPoints_mem (a := a.toAdd) (b := b.toAdd) hli
    fun k m n hm hn h c ↦ Subgroup.mem_iSup_of_mem k
      (Subgroup.mem_iSup_of_mem ⟨m, n, hm, hn, h⟩ ⟨_, rfl⟩)

end TauCeti.SplitMaximalTorus.RootGroups
