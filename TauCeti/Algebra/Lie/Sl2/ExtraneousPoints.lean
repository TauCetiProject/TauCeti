/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Weights.Eigenspace
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.ExtraneousPoints

/-!
# Extraneous points of exceptional nilpotent orbits and the adjoint representation

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, of exceptional type F₄, E₇ or E₈. The
central point of a nilpotent orbit is `h / 2`, for `h` the neutral element of an `sl₂` triple
`(h, e, f)` with `e` in the orbit. For seven orbits Ciubotaru and Harris list one more point
`x ∈ H`, called extraneous, which is a candidate for the real part of a Satake parameter and has to
be ruled out by comparing weight multiplicities. For the adjoint representation, write `n_y(i)` for
the dimension of the eigenspace of `ad (2y)` at the integer `i`. This file proves that there is a
largest `i₀` with `n_x(i₀) ≠ n_{h/2}(i₀)`, and that `n_x(i₀) > n_{h/2}(i₀)`:

| type | orbit | `i₀` | `n_x(i₀)` | `n_{h/2}(i₀)` | theorem |
|---|---|---|---|---|---|
| F₄ | B₃ | 8 | 2 | 1 | `TauCeti.finrank_eigenspace_ad_F4_B3` |
| F₄ | Ã₁ + A₁ | 4 | 1 | 0 | `TauCeti.finrank_eigenspace_ad_F4_A1_A1` |
| E₇ | D₅(a₁) + A₁ | 9 | 1 | 0 | `TauCeti.finrank_eigenspace_ad_E7_D5a1_A1` |
| E₈ | D₆ | 16 | 2 | 1 | `TauCeti.finrank_eigenspace_ad_E8_D6` |
| E₈ | A₆ | 13 | 1 | 0 | `TauCeti.finrank_eigenspace_ad_E8_A6` |
| E₈ | A₄ + A₂ | 9 | 1 | 0 | `TauCeti.finrank_eigenspace_ad_E8_A4_A2` |
| E₈ | A₂ + 2A₁ | 5 | 1 | 0 | `TauCeti.finrank_eigenspace_ad_E8_A2_A1_A1` |

This is the opposite of Property A (`Finsupp.mapDomain_fst_apply_le_mapDomain_snd_apply`): for an
array with rows symmetric about the diagonal whose margins agree above `i₀`, the row margin at `i₀`
is at most the column margin. So no such array has row margin `n_x` and column margin `n_{h/2}`.

**The orbits.** A statement about a named orbit has to be about its elements, not about a list of
numbers carrying the name. Number the simple roots `α₁, …, αᵣ` as in Bourbaki and choose a nonzero
root vector `xᵢ` for each. In the Bala--Carter labelling, six of the seven orbits are named after
the type of a standard Levi subalgebra in which they are regular, so they contain the sum of the
`xᵢ` over the simple roots of that subalgebra. The orbit D₅(a₁) + A₁ is distinguished but not
regular in the Levi subalgebra of type D₅ + A₁ with simple roots `α₁, …, α₅, α₇`. There

`e = x₁ + x₃ + ⁅x₄, x₂⁆ + x₅ + ⁅x₄, x₅⁆ + x₇`

is the nilpositive element of a triple whose neutral element takes the value `0` at the branch node
`α₄` and `2` at the other five simple roots, which is the weighted diagram defining the label
D₅(a₁); the triple is written down in `TauCeti.IsSerreSystem.isSl2TripleOrZero_D5a1_A1`. The
theorems hold for every `sl₂` triple whose nilpositive element is conjugate to the representative
under the group `Int(L)` of inner automorphisms, since the neutral elements of such triples are
conjugate too.

**The computation.** The neutral element built from the representative is an integral combination of
simple coroots, so the values of the simple roots at it are read off the Cartan matrix. The
multiplicities are then an adjoint root profile
(`RootPairing.Base.finrank_ad_eigenspace_eq_adjointRootProfile`), and the comparison is the root
count of
`TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/RootProfile/ExtraneousPoints.lean`.

The extraneous point enters through the values of the simple roots at `2x`, taken from the source,
and the statements are about any `z = 2x ∈ H` with these values. For the orbit B₃ of F₄ the source
prints `ω₁ + ω₂ + ½ω₃ + ½ω₄`, whose multiplicities do not agree with those of the orbit above `8`:
it has the weight `16`. The point used here is `ω₁ + ½ω₃ + ½ω₄`. That `x` belongs to the stratum
of the orbit is not used and not proved here.

## Main results

* `TauCeti.finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum`: the adjoint weight
  multiplicities of a triple whose nilpositive element is regular in a standard Levi subalgebra.
* `TauCeti.IsSerreSystem.isSl2TripleOrZero_D5a1_A1`: the triple of type D₅(a₁) + A₁ in E₇.
* The seven comparisons of the table.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2, Theorem 8.5 and Remark 8.6, §10.2, proof of Theorem 10.3, cases
  (4) and (5), and Appendix, Tables 2 and 3.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §8.2 and §8.4, for the Bala--Carter labels.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module
open scoped Matrix

namespace TauCeti

/-! ### A nilpositive element of type D₅(a₁) + A₁ in E₇ -/

/-- **The `sl₂` triple of type D₅(a₁) + A₁ in E₇.** For a Serre system of type E₇, numbered as in
Bourbaki but starting from `0`, the displayed elements satisfy the relations of an `sl₂` triple.
They all lie in the subalgebra of type D₅ + A₁ on the nodes `0, …, 4` and `6`. The neutral element
acts by `0` on the generator `E 3` of the branch node and by `2` on those of the other five nodes,
and the raising element is a sum of root vectors for six roots on which it acts by `2`. -/
theorem IsSerreSystem.isSl2TripleOrZero_D5a1_A1 {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {H E F : Fin 7 → L} (hs : IsSerreSystem R (CartanMatrix.E 7) H E F) :
    IsSl2TripleOrZero (6 • H 0 + 7 • H 1 + 10 • H 2 + 12 • H 3 + 7 • H 4 + H 6)
      (E 0 + E 2 + ⁅E 3, E 1⁆ + E 4 + ⁅E 3, E 4⁆ + E 6)
      (6 • F 0 + 10 • F 2 + 5 • ⁅F 3, F 2⁆ - 2 • F 1 - 7 • ⁅F 3, F 1⁆ + 2 • F 4 -
        5 • ⁅F 3, F 4⁆ + F 6) := by
  have hEF (i j : Fin 7) (hij : i ≠ j) : ⁅E i, F j⁆ = 0 := hs.lie_E_F_of_ne i j hij
  have hEFF (i j : Fin 7) : ⁅E i, ⁅F 3, F j⁆⁆ = ⁅⁅E i, F 3⁆, F j⁆ + ⁅F 3, ⁅E i, F j⁆⁆ :=
    leibniz_lie _ _ _
  have hEEF (i j : Fin 7) : ⁅⁅E 3, E i⁆, F j⁆ = ⁅E 3, ⁅E i, F j⁆⁆ - ⁅E i, ⁅E 3, F j⁆⁆ :=
    lie_lie _ _ _
  have hEEFF (i j : Fin 7) : ⁅⁅E 3, E i⁆, ⁅F 3, F j⁆⁆ =
      ⁅E 3, ⁅E i, ⁅F 3, F j⁆⁆⁆ - ⁅E i, ⁅E 3, ⁅F 3, F j⁆⁆⁆ := lie_lie _ _ _
  have hHEE (i j : Fin 7) : ⁅H i, ⁅E 3, E j⁆⁆ = ⁅⁅H i, E 3⁆, E j⁆ + ⁅E 3, ⁅H i, E j⁆⁆ :=
    leibniz_lie _ _ _
  have hHFF (i j : Fin 7) : ⁅H i, ⁅F 3, F j⁆⁆ = ⁅⁅H i, F 3⁆, F j⁆ + ⁅F 3, ⁅H i, F j⁆⁆ :=
    leibniz_lie _ _ _
  have hEH (i j : Fin 7) : ⁅E i, H j⁆ = -(CartanMatrix.E 7 j i • E i) := by
    rw [← lie_skew, hs.lie_H_E]
  have hFH (i j : Fin 7) : ⁅F i, H j⁆ = CartanMatrix.E 7 j i • F i := by
    rw [← lie_skew, hs.lie_H_F, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp [hEFF, hEEFF, hEEF, hs.lie_E_F_self, hEF, hs.lie_H_F, hEH, hFH, CartanMatrix.E]
    module
  · simp [hHEE, hs.lie_H_E, CartanMatrix.E, -lie_skew]
    module
  · simp [hHFF, hs.lie_H_F, CartanMatrix.E]
    module

/-! ### Neutral elements of named orbits and their adjoint profiles -/

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

section Orbit

variable {t : DynkinType} (ht : t.Valid) (σ : b.support ≃ Fin t.rank)
  (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j))
  {ι : Type*} [Fintype ι] {ν : ι → Fin t.rank} {c : ι → ℤ} {a : Fin t.rank → ℤ}
  (ha : ∀ i, ∑ k, c k * t.cartanMatrix i (ν k) = a i)

include hσ ha in
omit [LieAlgebra ℚ L] in
/-- The values of the simple roots at an integral combination of simple coroots are read off the
Cartan matrix. -/
theorem root_apply_sum_smul_coroot (i : b.support) :
    ((i : H.root) : Weight K H L) (∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k))) =
      (a (σ i) : K) := by
  have h (k : ι) : ((i : H.root) : Weight K H L) (coroot ((σ.symm (ν k) : H.root) :
      Weight K H L)) = (t.cartanMatrix (σ i) (ν k) : K) := by
    rw [← cartanMatrix_eq_apply_coroot b, hσ, Equiv.apply_symm_apply]
  rw [← ha, ← Weight.toLinear_apply]
  simp [h]

include ht hσ ha in
/-- **The adjoint multiplicities of an orbit with a known triple.** Suppose that `e₀` is the raising
element of a triple whose neutral element is the combination of simple coroots with coefficients
`c`, on which the simple roots take the values `a`. Then for every `sl₂` triple `(h, e, f)` with `e`
in the `Int(L)`-orbit of `e₀`, the multiplicities of `ad h` are the adjoint root profile of `a`. -/
theorem finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit {e₀ f₀ h e f : L}
    (T₀ : IsSl2TripleOrZero
      ((∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k)) : H) : L) e₀ f₀)
    (T : IsSl2Triple h e f) (he : e ∈ MulAction.orbit (intLieAlgebra K L) e₀) (m : ℤ) :
    finrank K ((ad K L h).eigenspace (m : K)) = t.adjointRootProfile ht a m := by
  -- `h₀ = 0` would give `e₀ = 0`, hence `e = 0`
  have h0 : ((∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k)) : H) : L) ≠ 0 := fun h0 ↦ by
    have := HasUniqueDiv.of_isTorsionFree K L
    obtain ⟨g, rfl⟩ := he
    exact T.e_ne_zero (by simp [T₀.e_eq_zero_iff.mpr h0])
  rw [(T₀.isSl2Triple h0).finrank_eigenspace_ad_eq_of_e_mem_orbit T he]
  exact b.finrank_ad_eigenspace_eq_adjointRootProfile ht σ hσ _ a
    (root_apply_sum_smul_coroot σ hσ ha) m

include ht hσ ha in
/-- **The adjoint multiplicities of the regular nilpotent orbit of a standard Levi subalgebra.** Let
`ν` list distinct simple roots, let `c` be the coefficients of a combination of their coroots at
which each of them takes the value `2`, and let `a` be the values of all simple roots at it. If the
nilpositive element of an `sl₂` triple `(h, e, f)` is conjugate to a sum of nonzero root vectors for
the simple roots listed by `ν`, then the multiplicities of `ad h` are the adjoint root profile of
`a`. -/
theorem finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    (hν : Function.Injective ν) (h2 : ∀ k, a (ν k) = 2) {x : ι → L}
    (hx : ∀ k, x k ∈ rootSpace H ((σ.symm (ν k) : H.root) : Weight K H L)) (hx0 : ∀ k, x k ≠ 0)
    {h e f : L} (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (∑ k, x k)) (m : ℤ) :
    finrank K ((ad K L h).eigenspace (m : K)) = t.adjointRootProfile ht a m := by
  -- the empty sum is not conjugate to a nilpositive element
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    obtain ⟨g, rfl⟩ := he
    exact T.e_ne_zero (by simp)
  have h2' (k : ι) : ((σ.symm (ν k) : H.root) : Weight K H L)
      (∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k))) = 2 := by
    rw [root_apply_sum_smul_coroot σ hσ ha, Equiv.apply_symm_apply, h2, Int.cast_ofNat]
  obtain ⟨f₀, -, T₀⟩ := exists_mem_negativeNilradical_isSl2Triple_sum
    (σ.symm.injective.comp hν) h2' rfl hx hx0
  exact finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit ht σ hσ ha T₀.isSl2TripleOrZero
    T he m

include ht hσ in
omit [LieAlgebra ℚ L] in
/-- A comparison of two adjoint root profiles, read as a comparison of the eigenspaces of `ad z` for
a Cartan element `z` with the first labels and of `ad h` for an element `h` whose multiplicities are
the second profile. -/
private theorem comparison_of_adjointRootProfile {h : L} {z : H} {a a' : Fin t.rank → ℤ}
    (hz : ∀ i : b.support, ((i : H.root) : Weight K H L) z = (a' (σ i) : K))
    (hh : ∀ m : ℤ, finrank K ((ad K L h).eigenspace (m : K)) = t.adjointRootProfile ht a m)
    {i₀ : ℤ} {μ : K} (hμ : (i₀ : K) = μ) {r s : ℕ}
    (hP : (∀ m : ℤ, i₀ < m → t.adjointRootProfile ht a' m = t.adjointRootProfile ht a m) ∧
      t.adjointRootProfile ht a' i₀ = r ∧ t.adjointRootProfile ht a i₀ = s) :
    (∀ m : ℤ, i₀ < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace μ) = r ∧
    finrank K ((ad K L h).eigenspace μ) = s := by
  subst hμ
  simpa only [b.finrank_ad_eigenspace_eq_adjointRootProfile ht σ hσ z a' hz, hh] using hP

end Orbit

/-! ### The comparisons

In each section `σ` numbers the simple roots as in Bourbaki, starting from `0`, and `x i` is a
nonzero root vector for the simple root numbered `i`. -/

section F4

variable (σ : b.support ≃ Fin 4)
  (hσ : ∀ i j, b.cartanMatrix i j = DynkinType.F4.cartanMatrix (σ i) (σ j)) {x : Fin 4 → L}
  (hx : ∀ i, x i ∈ rootSpace H ((σ.symm i : H.root) : Weight K H L)) (hx0 : ∀ i, x i ≠ 0)
  {h e f : L} {z : H}
include hσ hx hx0

/-- **F₄, orbit B₃.** Let `h` be the neutral element of a triple whose nilpositive element is
conjugate to a sum of nonzero root vectors for the simple roots `α₁, α₂, α₃`, that is, to a
regular nilpotent element of the standard Levi subalgebra of type B₃. If the simple roots take
the values `2, 0, 1, 1` at `z = 2x`, then `ad z` and `ad h` have the same multiplicities above
`8`, and at `8` the multiplicities `2` and `1`. -/
theorem finrank_eigenspace_ad_F4_B3 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 0 + x 1 + x 2))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![2, 0, 1, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 8 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (8 : K)) = 2 ∧
    finrank K ((ad K L h).eigenspace (8 : K)) = 1 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_F4 σ hσ (ν := (![0, 1, 2] : Fin 3 → Fin 4))
    (c := ![6, 10, 6]) (a := ![2, 2, 2, -6])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_F4]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_F4_B3 _)

/-- **F₄, orbit Ã₁ + A₁.** Let `h` be the neutral element of a triple whose nilpositive element
is conjugate to a sum of nonzero root vectors for the simple roots `α₁, α₄`, that is, to a
regular nilpotent element of the standard Levi subalgebra of type Ã₁ + A₁. If the simple roots
take the values `1, 0, 0, 1` at `z = 2x`, then `ad z` and `ad h` have the same multiplicities
above `4`, and at `4` the multiplicities `1` and `0`. -/
theorem finrank_eigenspace_ad_F4_A1_A1 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 0 + x 3))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![1, 0, 0, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 4 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (4 : K)) = 1 ∧
    finrank K ((ad K L h).eigenspace (4 : K)) = 0 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_F4 σ hσ (ν := (![0, 3] : Fin 2 → Fin 4))
    (c := ![1, 1]) (a := ![2, -1, -1, 2])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_F4]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_F4_A1_A1 _)

end F4

section E7

variable (σ : b.support ≃ Fin 7)
  (hσ : ∀ i j, b.cartanMatrix i j = DynkinType.E7.cartanMatrix (σ i) (σ j)) {x : Fin 7 → L}
  (hx : ∀ i, x i ∈ rootSpace H ((σ.symm i : H.root) : Weight K H L)) (hx0 : ∀ i, x i ≠ 0)
  {h e f : L} {z : H}
include hσ hx hx0

/-- **E₇, orbit D₅(a₁) + A₁.** Let `h` be the neutral element of a triple whose nilpositive
element is conjugate to `x₁ + x₃ + ⁅x₄, x₂⁆ + x₅ + ⁅x₄, x₅⁆ + x₇` for nonzero root vectors `xᵢ`
of the simple roots `αᵢ`, the nilpositive element of
`TauCeti.IsSerreSystem.isSl2TripleOrZero_D5a1_A1`. If the simple roots take the values `1, 1, 1,
0, 0, 1, 1` at `z = 2x`, then `ad z` and `ad h` have the same multiplicities above `9`, and at
`9` the multiplicities `1` and `0`. -/
theorem finrank_eigenspace_ad_E7_D5a1_A1 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L)
      (x 0 + x 2 + ⁅x 3, x 1⁆ + x 4 + ⁅x 3, x 4⁆ + x 6))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![1, 1, 1, 0, 0, 1, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 9 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (9 : K)) = 1 ∧
    finrank K ((ad K L h).eigenspace (9 : K)) = 0 := by
  obtain ⟨y, hS⟩ := exists_isSerreSystem_of_mem_rootSpace b (e := x ∘ σ)
    (fun i ↦ by simpa using hx (σ i)) fun i ↦ hx0 (σ i)
  have hA : b.cartanMatrixᵀ.submatrix σ.symm σ.symm = CartanMatrix.E 7 := by
    rw [← CartanMatrix.E_transpose, ← DynkinType.cartanMatrix_E7]
    ext i j
    simp [hσ]
  have ha : ∀ i, ∑ k, (![6, 7, 10, 12, 7, 0, 1] : Fin 7 → ℤ) k *
      DynkinType.E7.cartanMatrix i (id k) = (![2, 2, 2, 0, 2, -8, 2] : Fin 7 → ℤ) i := by
    simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_E7]
    decide
  have T₀ := hS.submatrix σ.symm.injective
  rw [hA] at T₀
  replace T₀ := T₀.isSl2TripleOrZero_D5a1_A1
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at T₀
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit DynkinType.valid_E7 σ hσ ha
    (by
      convert T₀ using 1
      simp [Fin.sum_univ_succ]
      module) T he
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_E7_D5a1_A1 _)

end E7

section E8

variable (σ : b.support ≃ Fin 8)
  (hσ : ∀ i j, b.cartanMatrix i j = DynkinType.E8.cartanMatrix (σ i) (σ j)) {x : Fin 8 → L}
  (hx : ∀ i, x i ∈ rootSpace H ((σ.symm i : H.root) : Weight K H L)) (hx0 : ∀ i, x i ≠ 0)
  {h e f : L} {z : H}
include hσ hx hx0

/-- **E₈, orbit D₆.** Let `h` be the neutral element of a triple whose nilpositive element is
conjugate to a sum of nonzero root vectors for the simple roots `α₂, …, α₇`, that is, to a
regular nilpotent element of the standard Levi subalgebra of type D₆. If the simple roots take
the values `2, 0, 0, 1, 0, 1, 0, 2` at `z = 2x`, then `ad z` and `ad h` have the same
multiplicities above `16`, and at `16` the multiplicities `2` and `1`. -/
theorem finrank_eigenspace_ad_E8_D6 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 1 + x 2 + x 3 + x 4 + x 5 + x 6))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![2, 0, 0, 1, 0, 1, 0, 2] (σ i) : ℤ)) :
    (∀ m : ℤ, 16 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (16 : K)) = 2 ∧
    finrank K ((ad K L h).eigenspace (16 : K)) = 1 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_E8 σ hσ (ν := (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8))
    (c := ![15, 15, 28, 24, 18, 10]) (a := ![-15, 2, 2, 2, 2, 2, 2, -10])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_E8]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_E8_D6 _)

/-- **E₈, orbit A₆.** Let `h` be the neutral element of a triple whose nilpositive element is
conjugate to a sum of nonzero root vectors for the simple roots `α₁, α₃, …, α₇`, that is, to a
regular nilpotent element of the standard Levi subalgebra of type A₆. If the simple roots take
the values `1, 0, 0, 1, 0, 0, 1, 1` at `z = 2x`, then `ad z` and `ad h` have the same
multiplicities above `13`, and at `13` the multiplicities `1` and `0`. -/
theorem finrank_eigenspace_ad_E8_A6 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 0 + x 2 + x 3 + x 4 + x 5 + x 6))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![1, 0, 0, 1, 0, 0, 1, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 13 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (13 : K)) = 1 ∧
    finrank K ((ad K L h).eigenspace (13 : K)) = 0 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_E8 σ hσ (ν := (![0, 2, 3, 4, 5, 6] : Fin 6 → Fin 8))
    (c := ![6, 10, 12, 12, 10, 6]) (a := ![2, -12, 2, 2, 2, 2, 2, -6])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_E8]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_E8_A6 _)

/-- **E₈, orbit A₄ + A₂.** Let `h` be the neutral element of a triple whose nilpositive element
is conjugate to a sum of nonzero root vectors for the simple roots `α₁, …, α₄, α₆, α₇`, that is,
to a regular nilpotent element of the standard Levi subalgebra of type A₄ + A₂. If the simple
roots take the values `1, 0, 0, 0, 1, 0, 0, 1` at `z = 2x`, then `ad z` and `ad h` have the same
multiplicities above `9`, and at `9` the multiplicities `1` and `0`. -/
theorem finrank_eigenspace_ad_E8_A4_A2 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 0 + x 1 + x 2 + x 3 + x 5 + x 6))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![1, 0, 0, 0, 1, 0, 0, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 9 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (9 : K)) = 1 ∧
    finrank K ((ad K L h).eigenspace (9 : K)) = 0 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_E8 σ hσ (ν := (![0, 1, 2, 3, 5, 6] : Fin 6 → Fin 8))
    (c := ![4, 4, 6, 6, 2, 2]) (a := ![2, 2, 2, 2, -8, 2, 2, -2])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_E8]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_E8_A4_A2 _)

/-- **E₈, orbit A₂ + 2A₁.** Let `h` be the neutral element of a triple whose nilpositive element
is conjugate to a sum of nonzero root vectors for the simple roots `α₁, α₃, α₅, α₇`, that is, to
a regular nilpotent element of the standard Levi subalgebra of type A₂ + 2A₁. If the simple
roots take the values `0, 1, 0, 0, 0, 0, 0, 1` at `z = 2x`, then `ad z` and `ad h` have the same
multiplicities above `5`, and at `5` the multiplicities `1` and `0`. -/
theorem finrank_eigenspace_ad_E8_A2_A1_A1 (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (x 0 + x 2 + x 4 + x 6))
    (hz : ∀ i : b.support, (i : Weight K H L) z = (![0, 1, 0, 0, 0, 0, 0, 1] (σ i) : ℤ)) :
    (∀ m : ℤ, 5 < m → finrank K ((ad K L (z : L)).eigenspace (m : K)) =
      finrank K ((ad K L h).eigenspace (m : K))) ∧
    finrank K ((ad K L (z : L)).eigenspace (5 : K)) = 1 ∧
    finrank K ((ad K L h).eigenspace (5 : K)) = 0 := by
  have hh := finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    DynkinType.valid_E8 σ hσ (ν := (![0, 2, 4, 6] : Fin 4 → Fin 8))
    (c := ![2, 2, 1, 1]) (a := ![2, 0, 2, -3, 2, -2, 2, -1])
    (by simp +instances only [DynkinType.rank, DynkinType.cartanMatrix_E8]; decide)
    (by simp +instances only [DynkinType.rank]; decide) (by decide)
    (fun _ ↦ hx _) (fun _ ↦ hx0 _) T
    (by simpa [Fin.sum_univ_succ, add_assoc] using he)
  exact comparison_of_adjointRootProfile _ σ hσ hz hh (Int.cast_ofNat _)
    (DynkinType.adjointRootProfile_E8_A2_A1_A1 _)

end E8

end TauCeti
