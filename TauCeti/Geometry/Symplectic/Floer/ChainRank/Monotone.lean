/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Map
public import TauCeti.Geometry.Symplectic.Floer.ChainRank
public import TauCeti.RingTheory.NovikovModule.Laurent.KernelOfMatrix

/-!
# The chain-rank bound for Floer counts on a positively monotone target

Let `(X, ω)` be a closed symplectic manifold whose first Chern number determines the area on
spherical classes, `ker c₁ ≤ ker ω`, as for a positively monotone target `ω = κ c₁`. Then the
first Chern number, hence the degree `2 c₁`, is injective on the period group
`Γ = PeriodGroup ω c` (`TauCeti.Floer.PeriodGroup.chern_injective_iff`). As in
`TauCeti.Geometry.Symplectic.Floer.ChainRank`, the counts of rigid Floer cylinders `D`, of the
Piunikhin–Salamon–Schwarz maps `Φ` and `Ψ` between the orbits and the critical points of a Morse
complex `M`, and of the homotopies `K` and `K'` between their composites and the identities, are
recorded class by class as generating series in a class group `G` mapping to `Γ`, subject to the
index conditions relative to reference caps and to the matrix identities given by the ends of the
one-dimensional moduli spaces.

On such a target the index condition of a count fixes the degree `2 c₁(q A)` of every class `A`
it counts, so its image under the coefficient comparison `q^A ↦ e^(-q A)` has at most one
exponent (`TauCeti.Floer.subsingleton_support_coefficientComparison_of_ker_le`): every entry of
the Floer matrices is a monomial. Read on the capped generators, the counts therefore have finite
rows, and they are Laurent kernels raising the cochain degree `n - μ` by the degree of the map
(`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison`): the finite Laurent
matrices of the positively monotone coefficient model. Composites of the kernels of matrices are
the kernels of their products (`TauCeti.NovikovModule.kernelComp_mapKernelOfMatrix`), so the
count identities become the kernel identities of a finite Laurent homotopy equivalence between the
Floer kernel and the Laurent extension `M ⊗_R R[Γ]` of the Morse matrix.

The specialization `t ↦ 1` of that equivalence, graded modulo `2`, gives a homotopy equivalence of
cyclic complexes, and over a field the chain-rank inequality
(`TauCeti.NovikovModule.sum_finrank_homology_le_card_of_laurentEquiv`) bounds the number of orbits
below by the total dimension of the Morse homology
(`TauCeti.Floer.sum_finrank_homology_le_card_of_ker_le`):

`#{contractible one-periodic orbits} ≥ ∑ⱼ dim_𝕜 Hʲ(M; 𝕜)`,

the nondegenerate Arnold bound of a positively monotone target once the Morse homology is
identified with the homology of `X`. Unlike the spherically `c₁`-zero case, the Floer Novikov ring
need not be a field here, and the bound goes through the finite Laurent model rather than through
the completed complex.

The index conditions and count identities are the hypotheses that the compactified moduli spaces
are to supply; no moduli space, orientation or count is constructed here.

## Main results

* `TauCeti.Floer.subsingleton_support_coefficientComparison_of_ker_le`: on a target with
  `ker c₁ ≤ ker ω`, the Floer image of a homogeneous count is a monomial.
* `TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison`: the kernel of the
  Floer image of homogeneous counts on capped generators is a Laurent kernel.
* `TauCeti.Floer.sum_finrank_homology_le_card_of_ker_le`: the number of orbits is at least the
  total dimension of the Morse homology.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229, the monotone case.
-/

public section

noncomputable section

namespace TauCeti.Floer

open NovikovModule NovikovSeries PeriodGroup Function

universe v

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)

section Monomial

variable {R : Type*} [Semiring R] {a : NovikovSeries R G ωG} {x y : ℤ}

/-- **Homogeneous counts give monomials on a target with `ker c₁ ≤ ker ω`.** If every spherical
class with vanishing first Chern number has vanishing area, as on a positively monotone target,
and every class counted by a series satisfies the index condition `y + 2 c₁(q A) = x`, then the
image of the series under the coefficient comparison has at most one exponent. -/
theorem subsingleton_support_coefficientComparison_of_ker_le (hker : c.ker ≤ ω.ker)
    (ha : ∀ A ∈ a.support, y + degree ω c (q A) = x) :
    (coefficientComparison q hq a).support.Subsingleton := by
  -- Every exponent of the image has degree `y - x`, and the degree is injective.
  have h := chern_support_coefficientComparison q hq ((degree ω c).comp q) (degree ω c)
    (fun _ ↦ rfl) (k := x - y) fun A hA ↦ by
      rw [AddMonoidHom.comp_apply]
      linarith [ha A hA]
  exact fun _ hγ _ hγ' ↦
    degree_injective_iff.2 (chern_injective_iff.2 hker) ((h _ hγ).trans (h _ hγ').symm)

end Monomial

section LaurentKernel

variable {R : Type*} [Semiring R] {ι₁ ι₀ : Type*} {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor (PeriodGroup ω c) (P₁ i)] [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
  (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) {d₁ : (Σ i, P₁ i) → ℤ} {d₀ : (Σ k, P₀ k) → ℤ}

/-- **Homogeneous counts on capped generators are Laurent kernels on a target with
`ker c₁ ≤ ker ω`.** Let `d₁` and `d₀` be cochain degrees `n - μ` of the capped generators, which
recapping by `γ` lowers by `2 c₁(γ)`. If every class `A` counted by the `(i, k)` entry of a matrix
`X` of class-indexed counts satisfies the index condition
`d₀(r₀ k) + 2 c₁(q A) = d₁(r₁ i) + ε` relative to the reference caps, then the kernel of the Floer
image of `X` is a Laurent kernel of degree `ε`: it is invariant under recapping, its rows are
finite, since each entry of the Floer image is a monomial
(`TauCeti.Floer.subsingleton_support_coefficientComparison_of_ker_le`), and it raises the cochain
degree by `ε`. -/
theorem isLaurentKernel_mapKernelOfMatrix_coefficientComparison [Finite ι₀]
    (hker : c.ker ≤ ω.ker) (hd₁ : ∀ i γ (D : P₁ i), d₁ ⟨i, γ +ᵥ D⟩ = d₁ ⟨i, D⟩ - degree ω c γ)
    (hd₀ : ∀ k γ (D : P₀ k), d₀ ⟨k, γ +ᵥ D⟩ = d₀ ⟨k, D⟩ - degree ω c γ) {ε : ℤ}
    {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, d₀ ⟨k, r₀ k⟩ + degree ω c (q A) = d₁ ⟨i, r₁ i⟩ + ε) :
    IsLaurentKernel d₁ d₀ ε (mapKernelOfMatrix r₁ r₀ (X.map (coefficientComparison q hq))) where
  apply_vadd_vadd := mapKernelOfMatrix_vadd r₁ r₀ _
  finite_support := by
    rintro ⟨i, D₁⟩
    -- In each orbit `k`, at most one capped generator carries a nonzero coefficient.
    have hk (k : ι₀) : (support fun D₀ : P₀ k ↦ mapKernelOfMatrix r₁ r₀
        (X.map (coefficientComparison q hq)) ⟨i, D₁⟩ ⟨k, D₀⟩).Subsingleton :=
      fun D₀ hD₀ D₀' hD₀' ↦ by
        rw [Function.mem_support, mapKernelOfMatrix_apply, Matrix.map_apply] at hD₀ hD₀'
        exact vsub_left_cancel <| sub_left_injective <|
          subsingleton_support_coefficientComparison_of_ker_le q hq hker (hX i k)
            (NovikovSeries.mem_support.2 hD₀) (NovikovSeries.mem_support.2 hD₀')
    exact (Set.finite_univ.sigma fun k _ ↦ (hk k).finite).subset fun ⟨_, _⟩ h ↦
      ⟨Set.mem_univ _, h⟩
  degree_eq p₁ p₀ h := by
    have e := grading_eq_of_mapKernelOfMatrix_coefficientComparison_ne_zero r₁ r₀ q hq
      (μ₁ := fun p ↦ -d₁ p) (μ₀ := fun p ↦ -d₀ p) (ε := ε)
      (fun i γ D ↦ by simp only [hd₁]; ring) (fun k γ D ↦ by simp only [hd₀]; ring)
      (fun i k A hA ↦ by linarith [hX i k A hA]) p₁ p₀ h
    linarith

end LaurentKernel

section Field

variable {𝕜 : Type*} [Field 𝕜] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁]
  [DecidableEq ι] {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι 𝕜}
  (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1) (hMM : M * M = 0)
  {D : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)} {Φ : Matrix ι ι₁ (NovikovSeries 𝕜 G ωG)}
  {Ψ : Matrix ι₁ ι (NovikovSeries 𝕜 G ωG)} {K : Matrix ι ι (NovikovSeries 𝕜 G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)}

/-- The cochain degree, modulo `2`, of the generator `⟨i, γ⟩` capped by `γ` relative to the
reference cap of the orbit `i` of reference degree `e i`. Recapping changes the cochain degree by
the even number `2 c₁(γ)`, so modulo `2` it is the reference degree. -/
private abbrev capDegreeModTwo {ι : Type*} (e : ι → ℤ) (p : Σ _ : ι, PeriodGroup ω c) : ZMod 2 :=
  ((e p.1 - degree ω c p.2 : ℤ) : ZMod 2)

private theorem capDegreeModTwo_eq {ι : Type*} (e : ι → ℤ) (p : Σ _ : ι, PeriodGroup ω c) :
    capDegreeModTwo e p = e p.1 := by
  obtain ⟨k, hk⟩ := even_degree ω c p.2
  rw [capDegreeModTwo, Int.cast_sub, hk, Int.cast_add, ← two_mul,
    show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_zero]

/-- The kernel of the Floer image of homogeneous counts between trivially capped generators, with
the reference caps `0`, is a Laurent kernel for the cochain degrees modulo `2`. -/
private theorem isLaurentKernel_capDegreeModTwo (hker : c.ker ≤ ω.ker) {ι₁ ι₀ : Type*}
    [Finite ι₀] {e₁ : ι₁ → ℤ} {e₀ : ι₀ → ℤ} {ε : ℤ} {ε' : ZMod 2} (hε : (ε : ZMod 2) = ε')
    {X : Matrix ι₁ ι₀ (NovikovSeries 𝕜 G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + degree ω c (q A) = e₁ i + ε) :
    IsLaurentKernel (capDegreeModTwo e₁) (capDegreeModTwo e₀) ε'
      (mapKernelOfMatrix (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c)
        (fun _ ↦ 0) (fun _ ↦ 0) (X.map (coefficientComparison q hq))) :=
  (isLaurentKernel_mapKernelOfMatrix_coefficientComparison q hq
    (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c) (fun _ ↦ 0) (fun _ ↦ 0) hker
    (d₁ := fun p ↦ e₁ p.1 - degree ω c p.2) (d₀ := fun p ↦ e₀ p.1 - degree ω c p.2)
    (fun i γ D ↦ by dsimp only; rw [vadd_eq_add, map_add]; ring)
    (fun k γ D ↦ by dsimp only; rw [vadd_eq_add, map_add]; ring)
    fun i k A hA ↦ by dsimp only; rw [map_zero, sub_zero, sub_zero]; exact hX i k A hA).intCast hε

/-- A homotopy identity `X Y - 1 = Z W + W Z` of matrices over the Floer Novikov ring gives the
corresponding identity of their kernels on the trivially capped generators. -/
private theorem kernelComp_sub_ite_eq_of_mul_sub_one {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq (PeriodGroup ω c)] {X : Matrix ι ι' (NovikovRing 𝕜 ω c)}
    {Y : Matrix ι' ι (NovikovRing 𝕜 ω c)} {Z W : Matrix ι ι (NovikovRing 𝕜 ω c)}
    (h : X * Y - 1 = Z * W + W * Z) (p p' : Σ _ : ι, PeriodGroup ω c) :
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) X)
        (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Y) p p' -
          (if p = p' then 1 else 0) =
      kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) W)
          (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Z) p p' +
        kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Z)
          (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) W) p p' := by
  have e := congrFun (congrFun (congrArg
    (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)) h) p) p'
  rw [mapKernelOfMatrix_sub, mapKernelOfMatrix_add, mapKernelOfMatrix_one] at e
  rw [kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix,
    add_comm]
  simpa only [Pi.sub_apply, Pi.add_apply] using e

include hq in
/-- **The chain-rank bound on a positively monotone target.** On a target where every spherical
class with vanishing first Chern number has vanishing area, if the class-indexed counts of Floer
cylinders on finitely many orbits, of PSS maps to and from a Morse complex `M` over a field `𝕜`
and of the homotopies between their composites and the identities satisfy the index conditions
and the identities of their moduli spaces, then there are at least as many orbits as the total
dimension of the Morse homology over `𝕜`, summed over any range `[a, b]` of degrees containing the
degrees of the critical points. -/
theorem sum_finrank_homology_le_card_of_ker_le (hker : c.ker ≤ ω.ker)
    (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
    (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
    (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
    (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
    (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
    (hDD : D * D = 0) (hΦD : M.map (algebraMap 𝕜 _) * Φ = Φ * D)
    (hΨD : D * Ψ = Ψ * M.map (algebraMap 𝕜 _))
    (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap 𝕜 _) * K + K * M.map (algebraMap 𝕜 _))
    (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D) (a b : ℤ) (ha : ∀ i, a ≤ e i) (hb : ∀ i, e i ≤ b) :
    ∑ j ∈ Finset.Icc a b, Module.finrank 𝕜 ((gradedMatrixComplex e M hM hMM).homology j) ≤
      Fintype.card ι₁ := by
  classical
  -- The count identities, carried to the Floer images.
  let Mf := M.map (algebraMap 𝕜 (NovikovRing 𝕜 ω c))
  have hDD' : D.map (coefficientComparison q hq) * D.map (coefficientComparison q hq) = 0 := by
    rw [← Matrix.map_mul, hDD, Matrix.map_zero _ (map_zero _)]
  have hΨΦ' : Ψ.map (coefficientComparison q hq) * Φ.map (coefficientComparison q hq) - 1 =
      D.map (coefficientComparison q hq) * K'.map (coefficientComparison q hq) +
        K'.map (coefficientComparison q hq) * D.map (coefficientComparison q hq) := by
    have h := congrArg (coefficientComparison q hq).mapMatrix hΨΦ
    simpa only [_root_.map_sub, _root_.map_one, _root_.map_add, RingHom.mapMatrix_apply,
      Matrix.map_mul] using h
  have hΦΨ' : Φ.map (coefficientComparison q hq) * Ψ.map (coefficientComparison q hq) - 1 =
      Mf * K.map (coefficientComparison q hq) + K.map (coefficientComparison q hq) * Mf := by
    have h := congrArg (coefficientComparison q hq).mapMatrix hΦΨ
    simp only [_root_.map_sub, _root_.map_one, _root_.map_add, RingHom.mapMatrix_apply,
      Matrix.map_mul] at h
    rwa [map_algebraMap_coefficientComparison q hq] at h
  -- The Laurent extension of the Morse matrix is the kernel of its matrix of constant series.
  have hMκ : laurentKernelOfMatrix M =
      mapKernelOfMatrix (fun _ : ι ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Mf := by
    refine (laurentKernelOfMatrix_eq_mapKernelOfMatrix (N := -area ω c) M).trans
      (congrArg _ (Matrix.ext fun i k ↦ ?_))
    simp only [Mf, Matrix.of_apply, Matrix.map_apply, NovikovSeries.algebraMap_self_apply]
  refine sum_finrank_homology_le_card_of_laurentEquiv hM hMM (capDegreeModTwo_eq e) a b ha hb
    (fun i γ p ↦ by rw [capDegreeModTwo_eq, capDegreeModTwo_eq])
    (isLaurentKernel_capDegreeModTwo q hq hker Int.cast_one hD)
    (fun p p' ↦ by
      rw [kernelComp_mapKernelOfMatrix, hDD']
      simp)
    (isLaurentKernel_capDegreeModTwo q hq hker Int.cast_zero fun i k A hA ↦ by
      rw [add_zero]; exact hΨ i k A hA)
    (isLaurentKernel_capDegreeModTwo q hq hker Int.cast_zero fun i k A hA ↦ by
      rw [add_zero]; exact hΦ i k A hA)
    (isLaurentKernel_capDegreeModTwo q hq hker (ε := -1) (by simp) fun i k A hA ↦ by
      linarith [hK' i k A hA])
    (isLaurentKernel_capDegreeModTwo q hq hker (ε := -1) (by simp) fun i k A hA ↦ by
      linarith [hK i k A hA])
    (fun p p' ↦ by
      rw [hMκ, kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix,
        map_coefficientComparison_mul_eq_mul_algebraMap q hq hΨD])
    (fun p p' ↦ by
      rw [hMκ, kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix,
        algebraMap_mul_map_coefficientComparison_eq q hq hΦD])
    (kernelComp_sub_ite_eq_of_mul_sub_one hΨΦ') ?_
  rw [hMκ]
  exact kernelComp_sub_ite_eq_of_mul_sub_one hΦΨ'

end Field

end TauCeti.Floer
