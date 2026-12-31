/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Quaternion.Matching.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Group.Units.CompactQuotient
import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Transfer of locally constant class functions along matching

Let `K` be a nonarchimedean local field and let `D = ℍ[K,c₁,c₂,c₃]` be a quaternion division
algebra such that every elliptic element of `GL₂(K)` matches an element of `D`. Conjugacy classes of
`Dˣ` are determined by the reduced trace and the reduced norm, and elliptic conjugacy classes of
`GL₂(K)` by the trace and the determinant, so a class function `θ` on `Dˣ` prescribes a function on
the elements of `GL₂(K)` which match an element of `Dˣ`: the elliptic ones and those with a double
eigenvalue in `K`. This file shows that if `θ` is locally constant, then this function can be
extended to a locally constant function `Φ` on the whole of `GL₂(K)`, which still depends only on
the characteristic polynomial.

The point is the behaviour at the scalar matrices, where the elliptic elements accumulate and which
are also limits of split elements. Let `p` be the map `u ↦ (trd u, nrd u)` on `Dˣ` and `q` the map
`(a, b) ↦ (a + b, a * b)` on `Kˣ × Kˣ`, both with values in `K × Kˣ`. Both maps are proper, and
every point of `K × Kˣ` is in the image of one of them, as a monic quadratic polynomial is split or
is the reduced characteristic polynomial of an element of `D`. So `K × Kˣ` has the quotient topology
of `Dˣ ⊕ Kˣ × Kˣ`, and it is enough to extend `θ` to a locally constant function on `Kˣ × Kˣ`
compatible with the identifications made by `p` and `q`. The two images meet in the characteristic
polynomials of scalars, so one can take the function equal to `θ a` at `(a, b)` if `θ a = θ b`, and
to `0` otherwise.

For the function `Φ` obtained in this way, translation by a central element is compatible with the
one on `Dˣ`. In particular `Φ` has the central character of `θ` if `θ` has one.

## Main results

* `TauCeti.QuaternionAlgebra.exists_isLocallyConstant_eq_of_isMatching`: the locally constant
  extension of a class function on `Dˣ`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §§15–16.
-/

public section

open Matrix Topology
open scoped _root_.Quaternion

open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}

/-! ### The function on pairs of scalars -/

section SplitValue

variable {E : Type*} [Zero E]

open Classical in
/-- The common value of `x` and `y` if they agree, and `0` otherwise. -/
private noncomputable def commonValue (x y : E) : E := if x = y then x else 0

private theorem commonValue_self (x : E) : commonValue x x = x := ite_eq_left rfl

private theorem commonValue_comm (x y : E) : commonValue x y = commonValue y x := by
  unfold commonValue
  split_ifs <;> simp_all

private theorem commonValue_map {σ : E → E} (hσ : σ 0 = 0) (hinj : Function.Injective σ) (x y : E) :
    commonValue (σ x) (σ y) = σ (commonValue x y) := by
  unfold commonValue
  split_ifs <;> simp_all [hinj.eq_iff]

/-- The value at the pair `(a, b)` of the extension of `θ` to split characteristic polynomials: the
common value of `θ` at the scalars `a` and `b` if they agree, and `0` otherwise. -/
private noncomputable def splitValue (θ : ℍ[K,c₁,c₂,c₃]ˣ → E) (x : Kˣ × Kˣ) : E :=
  commonValue (θ (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom x.1))
    (θ (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom x.2))

private theorem splitValue_mul (θ : ℍ[K,c₁,c₂,c₃]ˣ → E) {z : Kˣ} {σ : E → E} (hσ : σ 0 = 0)
    (hinj : Function.Injective σ)
    (hz : ∀ u, θ (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z * u) = σ (θ u)) (a b : Kˣ) :
    splitValue θ (z * a, z * b) = σ (splitValue θ (a, b)) := by
  simp only [splitValue, map_mul, hz, commonValue_map hσ hinj]

private theorem isLocallyConstant_splitValue [TopologicalSpace K]
    [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]
    {θ : ℍ[K,c₁,c₂,c₃]ˣ → E} (hθ : IsLocallyConstant θ) : IsLocallyConstant (splitValue θ) := by
  have hι : Continuous (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom) :=
    Units.continuous_map (continuous_algebraMap K ℍ[K,c₁,c₂,c₃])
  exact ((hθ.comp_continuous (hι.comp continuous_fst)).prodMk
    (hθ.comp_continuous (hι.comp continuous_snd))).comp fun e ↦ commonValue e.1 e.2

end SplitValue

/-! ### The coefficients of characteristic polynomials -/

/-- The reduced trace and the reduced norm of a unit. -/
private noncomputable abbrev trdNrd (u : ℍ[K,c₁,c₂,c₃]ˣ) : K × Kˣ :=
  (reducedTrace c₁ c₂ c₃ u, Units.map (normFormMonoidHom c₁ c₂ c₃) u)

/-- The sum and the product of a pair of units. -/
private abbrev addMul (x : Kˣ × Kˣ) : K × Kˣ := (x.1 + x.2, x.1 * x.2)

/-- Every monic quadratic polynomial with nonzero constant coefficient is split or is the reduced
characteristic polynomial of a quaternion. -/
private theorem surjective_sumElim
    (hD : ∀ g : GL (Fin 2) K, Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly →
      ∃ x : ℍ[K,c₁,c₂,c₃], IsMatching x g) :
    Function.Surjective (Sum.elim (trdNrd (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)) addMul) := by
  intro ⟨s, n⟩
  by_cases h : Irreducible (companionGL s n).val.charpoly
  · obtain ⟨x, hx⟩ := hD _ h
    obtain ⟨u, rfl⟩ := hx.isUnit_iff.2 (companionGL s n).isUnit
    exact ⟨.inl u, Prod.ext (by simpa using hx.trace_eq.symm) (by simpa using hx.det_units_eq.symm)⟩
  · obtain ⟨a, b, h0, h1⟩ := ((charpoly_monic _).not_irreducible_iff_exists_add_mul_eq_coeff
      (by simp [charpoly_natDegree_eq_dim])).1 h
    replace h0 : a * b = n := by simpa [charpoly_fin_two] using h0.symm
    replace h1 : a + b = -s := by simpa [charpoly_fin_two] using h1.symm
    have hab : a * b ≠ 0 := h0 ▸ n.ne_zero
    refine ⟨.inr (-.mk0 a (left_ne_zero_of_mul hab), -.mk0 b (right_ne_zero_of_mul hab)),
      Prod.ext ?_ (Units.ext ?_)⟩
    · simpa [add_comm] using congrArg (-·) h1
    · simp [h0]

variable [IsDomain ℍ[K,c₁,c₂,c₃]]

/-- If the reduced characteristic polynomial of `u` is `(X - a) * (X - b)`, then `a = b` and `u` is
the scalar `a`. -/
private theorem eq_of_trdNrd_eq_addMul {u : ℍ[K,c₁,c₂,c₃]ˣ} {a b : Kˣ}
    (h : trdNrd u = addMul (a, b)) :
    a = b ∧ u = Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom a := by
  obtain ⟨ht, hn⟩ := Prod.ext_iff.1 h
  replace ht : reducedTrace c₁ c₂ c₃ u = a + b := ht
  replace hn : normForm c₁ c₂ c₃ (u : ℍ[K,c₁,c₂,c₃]) = a * b := by simpa using congrArg Units.val hn
  have hu : (u : ℍ[K,c₁,c₂,c₃]) ∈ (algebraMap K ℍ[K,c₁,c₂,c₃]).range := by
    by_contra hu
    refine (irreducible_reducedCharpoly_iff.2 hu).not_isRoot_of_natDegree_ne_one
      (by simp [natDegree_reducedCharpoly]) (x := (a : K)) ?_
    simp [reducedCharpoly_def, ht, hn]
    ring
  obtain ⟨r, hr⟩ := hu
  have h2r : 2 * r = a + b := by simpa [← hr] using ht
  have hrr : r ^ 2 = a * b := by simpa [← hr] using hn
  have hra : r = a := by
    obtain h0 | h0 := mul_eq_zero.1 (show (r - a) * (r - b) = 0 by linear_combination r * h2r - hrr)
    · linear_combination h0
    · linear_combination h2r - h0
  exact ⟨Units.ext (by linear_combination h2r - 2 * hra), Units.ext (by simp [← hr, hra])⟩

/-- A class function on `Dˣ` and its extension to pairs of scalars define together a function of the
characteristic polynomial. -/
private theorem factorsThrough_sumElim {E : Type*} [Zero E] {θ : ℍ[K,c₁,c₂,c₃]ˣ → E}
    (hθ : ∀ u v, IsConj u v → θ u = θ v) :
    Function.FactorsThrough (Sum.elim θ (splitValue θ)) (Sum.elim trdNrd addMul) := by
  have key {u : ℍ[K,c₁,c₂,c₃]ˣ} {x : Kˣ × Kˣ} (h : trdNrd u = addMul x) : θ u = splitValue θ x := by
    obtain ⟨h1, rfl⟩ := eq_of_trdNrd_eq_addMul h
    simp [splitValue, ← h1, commonValue_self]
  rintro (u | ⟨a, b⟩) (v | ⟨c, d⟩) h
  · simp only [Sum.elim_inl, Prod.mk.injEq] at h ⊢
    refine hθ _ _ (_root_.IsConj.units_val_iff.1 (isConj_iff_reducedCharpoly_eq.2 ?_))
    exact reducedCharpoly_eq_iff.2 ⟨h.1, by simpa using congrArg Units.val h.2⟩
  · exact key h
  · exact (key h.symm).symm
  · obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    replace h : (a + b : K) = c + d := h
    replace h' : a * b = c * d := h'
    have h'' : (a : K) * b = c * d := by exact_mod_cast h'
    obtain h | h := mul_eq_zero.1
      (show ((a : K) - c) * (a - d) = 0 by linear_combination a * h - h'')
    · obtain rfl : a = c := Units.ext (sub_eq_zero.1 h)
      rw [mul_left_cancel h']
    · obtain rfl : a = d := Units.ext (sub_eq_zero.1 h)
      rw [mul_comm c, mul_left_cancel_iff] at h'
      exact h' ▸ commonValue_comm _ _

/-! ### The extension -/

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace ℍ[K,c₁,c₂,c₃]] [IsModuleTopology K ℍ[K,c₁,c₂,c₃]]

/-- The space of characteristic polynomials of elements of `GL₂(K)` has the quotient topology for
the coefficient maps on `Dˣ` and on pairs of eigenvalues, because both maps are proper. -/
private theorem isQuotientMap_sumElim
    (hD : ∀ g : GL (Fin 2) K, Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly →
      ∃ x : ℍ[K,c₁,c₂,c₃], IsMatching x g) :
    IsQuotientMap (Sum.elim (trdNrd (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)) addMul) := by
  obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
  have ht : IsTopologicallyNilpotent ((Units.mk0 y (by simpa using hy0) : Kˣ) : K) :=
    isTopologicallyNilpotent_of_valuation_lt_one hy1
  have hp := isProperMap_prodMk_reducedTrace_normFormMonoidHom c₁ c₂ c₃ ht
  have hq := Units.isProperMap_prodMk_add_mul ht
  exact (hp.isClosedMap.sumElim hq.isClosedMap).isQuotientMap
    (hp.continuous.sumElim hq.continuous) (surjective_sumElim hD)

/-- **Locally constant class functions transfer along matching.** Let `D = ℍ[K,c₁,c₂,c₃]` be a
quaternion division algebra over a nonarchimedean local field `K` such that every elliptic element
of `GL₂(K)` matches an element of `D`. For every locally constant class function `θ` on `Dˣ` there
is a locally constant function `Φ` on `GL₂(K)` which depends only on the characteristic polynomial
and satisfies `Φ g = θ u` whenever `u` and `g` match. If translating the variable of `θ` by a scalar
`z` amounts to applying an injective map `σ` with `σ 0 = 0` to its values, then the same holds for
`Φ`.

For `D = ℍ[K,a,b]` with `a b : Kˣ` and `2` invertible in `K`, the hypothesis `hD` is
`TauCeti.QuaternionAlgebra.exists_isMatching_of_isNonarchimedeanLocalField`. -/
theorem exists_isLocallyConstant_eq_of_isMatching
    (hD : ∀ g : GL (Fin 2) K, Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly →
      ∃ x : ℍ[K,c₁,c₂,c₃], IsMatching x g)
    {E : Type*} [Zero E] {θ : ℍ[K,c₁,c₂,c₃]ˣ → E} (hθ : IsLocallyConstant θ)
    (hconj : ∀ u v, IsConj u v → θ u = θ v) :
    ∃ Φ : GL (Fin 2) K → E, IsLocallyConstant Φ ∧
      (∀ g h : GL (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K).charpoly =
        (h : Matrix (Fin 2) (Fin 2) K).charpoly → Φ g = Φ h) ∧
      (∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,c₁,c₂,c₃]) g → Φ g = θ u) ∧
      ∀ (z : Kˣ) (σ : E → E), σ 0 = 0 → Function.Injective σ →
        (∀ u, θ (Units.map (algebraMap K ℍ[K,c₁,c₂,c₃]).toMonoidHom z * u) = σ (θ u)) →
          ∀ g, Φ (GeneralLinearGroup.scalar (Fin 2) z * g) = σ (Φ g) := by
  let F : K × Kˣ → E := Function.extend (Sum.elim trdNrd addMul) (Sum.elim θ (splitValue θ)) 0
  have hF (x) : F (Sum.elim trdNrd addMul x) = Sum.elim θ (splitValue θ) x :=
    (factorsThrough_sumElim hconj).extend_apply 0 x
  have hFu (u : ℍ[K,c₁,c₂,c₃]ˣ) : F (trdNrd u) = θ u := hF (.inl u)
  have hFs (x : Kˣ × Kˣ) : F (addMul x) = splitValue θ x := hF (.inr x)
  have hFc : IsLocallyConstant F := by
    rw [← (isQuotientMap_sumElim hD).isLocallyConstant_comp_iff,
      show F ∘ _ = _ from funext hF, IsLocallyConstant.iff_isOpen_fiber]
    exact fun e ↦ isOpen_sum_iff.2
      ⟨hθ.isOpen_fiber e, (isLocallyConstant_splitValue hθ).isOpen_fiber e⟩
  refine ⟨fun g ↦ F (g.val.trace, GeneralLinearGroup.det g),
    hFc.comp_continuous (Units.continuous_val.matrix_trace.prodMk (by fun_prop)),
    fun g h hgh ↦ ?_, fun u g hu ↦ ?_, fun z σ hσ hinj hz g ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (charpoly_eq_charpoly_iff_fin_two _ _).1 hgh
    exact congrArg F (Prod.ext h1 (Units.ext h2))
  · simp only [hu.trace_eq, hu.det_units_eq, hFu]
  · have key (y : K × Kˣ) : F (z * y.1, z ^ 2 * y.2) = σ (F y) := by
      obtain ⟨u | ⟨a, b⟩, rfl⟩ := surjective_sumElim hD y
      · rw [Sum.elim_inl, hFu, ← hz, ← hFu]
        congr 1
        ext <;> simp [QuaternionAlgebra.coe_mul_eq_smul]
      · rw [Sum.elim_inr, hFs, ← splitValue_mul θ hσ hinj hz, ← hFs]
        congr 1
        ext <;> simp <;> ring
    convert key (g.val.trace, GeneralLinearGroup.det g) using 3
    · simp [Matrix.trace, mul_add]
    · ext
      simp

end TauCeti.QuaternionAlgebra
