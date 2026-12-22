/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.QuotientType
public import TauCeti.RingTheory.WittVector.TypeLocus
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The bounded pieces of the functor of Witt vector lattices

Let `p` be a prime and `μ : Fin n → ℕ`. This file defines the bounded piece `Gr_{≤μ}` of the functor
of Witt vector lattices of `GL_n` (`TauCeti.AffineGrassmannian.wittLatticeFunctor`). Its points over
a reduced ring `A` with `p = 0` are the lattices `Λ ⊆ W(A)ⁿ` such that, for every map from `A` to a
perfect field `K` of characteristic `p`, the quotient `W(K)ⁿ ⧸ Λ_K` has type at most `μ` in the
dominance order (`TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`).

The main result is that `Gr_{≤μ}` is closed: for a lattice `Λ` over a coefficient ring `A` there is
an ideal `I` of `A` such that a map `A → A'` to a perfect ring carries `Λ` into `Gr_{≤μ}` exactly
when it kills `I`. One may replace `A` by its perfection, and then there are two steps.

* The inclusion `Λ ⊆ W(A)ⁿ` is a closed condition
  (`TauCeti.AffineGrassmannian.wittIncidenceIdeal_le_ker_iff`).
* For a lattice with `p ^ m W(A)ⁿ ⊆ Λ ⊆ W(A)ⁿ`, Fitting ideals cut out the points where the type `ν`
  of `W(K)ⁿ ⧸ Λ_K` satisfies `∑ i, min k (μ i) ≤ ∑ i, min k (ν i)` for all `k`
  (`TauCeti.wittTypeLeIdeal`). For type at most `μ` the totals of `μ` and `ν` must also agree. The
  inequalities give `∑ i, μ i ≤ ∑ i, ν i`, and the reverse inequality says that `Λ_K ⧸ p ^ m W(K)ⁿ`
  has length at least `m n - ∑ i, μ i`, which is a condition of the same kind for the quotient
  `Λ ⧸ p ^ m W(A)ⁿ`.

Over a perfect field `k`, the points of `Gr_{≤μ}` are the lattices `Λ ⊆ W(k)ⁿ` for which
`W(k)ⁿ ⧸ Λ` has type at most `μ`, or equivalently carries a Demazure filtration of type `μ`. Over
any coefficient ring, a lattice `Λ ⊆ W(A)ⁿ` whose quotient carries such a filtration lies in
`Gr_{≤μ}`.

The definition is pointwise, so it is meant for perfect rings, where perfect fields detect
inclusions of lattices (`TauCeti.AffineGrassmannian.le_iff_forall_perfectField`). Over other reduced
rings they do not. For example, over the field `A = 𝔽_p(t)` the lattices `p W(A)` and `V[t] W(A)`,
where `V` is the Verschiebung, are different, but they have the same base change to every perfect
field, since `V[t] = p [t ^ (1 / p)]` there.

## Main definitions

* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor p n μ`: the bounded piece `Gr_{≤μ}`.

## Main results

* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_iff`: explicit equations for
  the locus where a lattice between `p ^ m W(A)ⁿ` and `W(A)ⁿ` has quotient type at most `μ`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff`: `Gr_{≤μ}` is
  closed.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE`,
  `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration`:
  the points of `Gr_{≤μ}` over a perfect field.
* `TauCeti.AffineGrassmannian.mem_schubertWittLatticeSubfunctor_of_demazureFiltration`: a lattice
  with a Demazure filtration of type `μ` on its quotient lies in `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_mono`: `Gr_{≤μ}` increases with `μ` in
  the dominance order.
* `TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor_obj_subset_bounded`: on perfect rings,
  the lattices in `Gr_{≤μ}` contain `p ^ m W(A)ⁿ` when no part of `μ` exceeds `m`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory IsLocalRing Module
open scoped TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Ideal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the columns of `μ` are bounded by those of `ν`, the total of `μ` is at most that of `ν`. -/
private theorem sum_le_sum_of_forall_sum_min_le {μ : ι → ℕ} {ν : κ → ℕ}
    (h : ∀ k, ∑ i, min k (μ i) ≤ ∑ l, min k (ν l)) : ∑ i, μ i ≤ ∑ l, ν l := by
  have h₁ : ∑ i, min (∑ j, μ j) (μ i) = ∑ i, μ i := Finset.sum_congr rfl fun i hi ↦
    min_eq_right (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  exact h₁ ▸ (h _).trans (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)

/-- The columns of a single part `c` are bounded by those of `ν` exactly when `c` is at most the
total of `ν`. -/
private theorem forall_sum_unit_min_le_iff {c : ℕ} {ν : κ → ℕ} :
    (∀ k, ∑ _i : Unit, min k c ≤ ∑ l, min k (ν l)) ↔ c ≤ ∑ l, ν l := by
  refine ⟨fun h ↦ by simpa using sum_le_sum_of_forall_sum_min_le (μ := fun _ : Unit ↦ c) h,
    fun h k ↦ ?_⟩
  rw [Finset.univ_unique, Finset.sum_singleton]
  by_cases hk : ∃ l, k ≤ ν l
  · obtain ⟨l, hl⟩ := hk
    exact (min_le_left _ _).trans ((min_eq_left hl).ge.trans
      (Finset.single_le_sum (f := fun l ↦ min k (ν l)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ l)))
  · push Not at hk
    rw [Finset.sum_congr rfl fun l _ ↦ min_eq_right (hk l).le]
    exact (min_le_right _ _).trans h

variable {A : Type*} [CommRing A]
  [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
  {K : Type*} [Field K] [CharP K p] [PerfectRing K p]

/-- **Quotient type at most `μ` is a closed condition.** Let `Λ` be a `W(A)`-lattice with
`p ^ m W(A)^ι ⊆ Λ ⊆ W(A)^ι`, and let `ψ` be a ring map from `A` to a perfect field `K` of
characteristic `p`. The base change of `Λ` along `W(ψ)` has quotient type at most `μ` exactly when
`ψ` kills two ideals. The first cuts out the locus where the type `ν` of `W(A)^ι ⧸ Λ` satisfies
`∑ i, min k (μ i) ≤ ∑ i, min k (ν i)` for all `k`. The second cuts out the locus where
`Λ ⧸ p ^ m W(A)^ι` has length at least `m #ι - ∑ i, μ i`, which bounds the length of `W(A)^ι ⧸ Λ`
above by `∑ i, μ i`. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_iff [DecidableEq ι] {μ : ι → ℕ} {m : ℕ}
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : Λ ≤ standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
    (hm : diagonal (fun _ ↦ (m : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A)) ≤ Λ)
    (ψ : A →+* K) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ ↔
      wittTypeLeIdeal p A (RelQuotient (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ) μ ⊔
        wittTypeLeIdeal p A (RelQuotient Λ
          (diagonal (fun _ ↦ (m : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A))))
            (fun _ : Unit ↦ Fintype.card ι * m - ∑ i, μ i) ≤ RingHom.ker ψ := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  have huK := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : 𝕎 K)) (p : 𝕎 K)
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hΛ
  have hmK := awayNatCastBaseChange_mono (WittVector.map ψ) hm
  have e₁ := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) hΛ
  have e₂ := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) hm
  rw [awayNatCastBaseChange_standard] at hΛK e₁
  rw [awayNatCastBaseChange_diagonal _ _ _ huK] at hmK e₂
  set ΛK := Λ.awayNatCastBaseChange (WittVector.map ψ)
  -- The types of `W(K)^ι ⧸ Λ_K` and `Λ_K ⧸ p ^ m W(K)^ι`.
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K)) ΛK
  obtain ⟨ν', -, ⟨f'⟩⟩ := IsDiscreteValuationRing.exists_monotone_linearEquiv_pi_quotient_pow
    (isFiniteLength_relQuotient (Submonoid.powers (p : 𝕎 K)) ΛK (diagonal (fun _ ↦ (m : ℤ)) huK))
    le_rfl
  -- Their lengths add up to that of `W(K)^ι ⧸ p ^ m W(K)^ι`.
  have hsum : Fintype.card ι * m = ∑ l, ν' l + ∑ i, ν i := by
    have h := length_relQuotient_eq_add hmK hΛK
    have hd : Module.length (𝕎 K) (RelQuotient (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι)
        (diagonal (fun _ ↦ (m : ℤ)) huK)) = (Fintype.card ι * m : ℕ) := by
      simpa using (hasQuotientTypeLE_diagonal (WittVector.irreducible p) huK
        (fun _ : ι ↦ m)).length_relQuotient
    rw [hd, f.length_eq, f'.length_eq, IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal,
      IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal] at h
    exact_mod_cast h
  rw [hasQuotientTypeLE_iff_sum_min_le hΛK f, sup_le_iff,
    wittTypeLeIdeal_le_ker_iff ψ rfl (e₁.trans f), wittTypeLeIdeal_le_ker_iff ψ rfl (e₂.trans f'),
    forall_sum_unit_min_le_iff, and_comm]
  refine and_congr_right fun h ↦ ?_
  have := sum_le_sum_of_forall_sum_min_le h
  omega

/-- **Demazure filtrations bound the quotient type.** If the quotient `W(A)^ι ⧸ Λ` of a lattice
`Λ ⊆ W(A)^ι` carries a Demazure filtration of type `μ` for the ideal `(p)`, then the base change of
`Λ` along `W(ψ)` has quotient type at most `μ` for every ring map `ψ` from `A` to a perfect field of
characteristic `p`. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_of_demazureFiltration {μ : ι → ℕ}
    {Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A)) (ι → Localization.Away (p : 𝕎 A))}
    (hΛ : Λ ≤ standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι)
    (F : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A) (Localization.Away (p : 𝕎 A)) ι) Λ)) (ψ : A →+* K) :
    (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ := by
  let := (WittVector.map (p := p) ψ).toAlgebra
  have hΛK := awayNatCastBaseChange_mono (WittVector.map ψ) hΛ
  have e := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map ψ) hΛ
  rw [awayNatCastBaseChange_standard] at hΛK e
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 K))
    (Λ.awayNatCastBaseChange (WittVector.map ψ))
  -- `W(K)` has no `p`-torsion, so the filtration base changes to `W(K)`.
  have hreg : IsSMulRegular (𝕎 K) (p : 𝕎 A) := fun x y hxy ↦
    mul_left_cancel₀ (WittVector.p_ne_zero p K) (by simpa [Algebra.smul_def] using hxy)
  have F' := F.baseChange (𝕎 K) ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mpr
    hreg.span_singleton_subtype_rTensor_injective)
  have hI : (Ideal.span {(p : 𝕎 A)}).map (algebraMap (𝕎 A) (𝕎 K)) = maximalIdeal (𝕎 K) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast,
      (WittVector.irreducible p).maximalIdeal_eq]
  rw [hI] at F'
  exact (hasQuotientTypeLE_iff_sum_min_le hΛK f).mpr
    ((Ideal.DemazureFiltration.nonempty_iff_sum_min_le (e.trans f)).mp ⟨F'⟩)

end Ideal

variable {n : ℕ}

variable (p n) in
/-- **The bounded piece `Gr_{≤μ}` of the Witt vector lattice functor.** For `μ : Fin n → ℕ`, the
subfunctor of lattices `Λ ⊆ W(A)ⁿ` such that, for every ring map `φ` from `A` to a perfect field `K`
of characteristic `p`, the quotient of `W(K)ⁿ` by the base change of `Λ` has type at most `μ` in the
dominance order (`TauCeti.ProjectiveLattice.HasQuotientTypeLE`). -/
noncomputable def schubertWittLatticeSubfunctor (μ : Fin n → ℕ) :
    Subfunctor (wittLatticeFunctor.{u} p n) where
  obj A := {Λ | Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
    ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}
  map f Λ hΛ := by
    refine ⟨?_, fun K _ _ _ φ ↦ ?_⟩
    · rw [← awayNatCastBaseChange_standard (WittVector.map f.hom.hom)]
      exact awayNatCastBaseChange_mono _ hΛ.1
    · rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
      exact hΛ.2 (φ.comp f.hom.hom)

variable {μ : Fin n → ℕ} {A A' : (isReducedFpAlgebra.{u} p).FullSubcategory}

/-- A lattice lies in the bounded piece `Gr_{≤μ}` exactly when it is contained in the standard
lattice and has quotient type at most `μ` at every map to a perfect field. -/
theorem mem_schubertWittLatticeSubfunctor {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A ↔
      Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) ∧
        ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
          (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  Iff.rfl

/-- Over a perfect ring, a lattice lies in the bounded piece `Gr_{≤μ}` as soon as it has quotient
type at most `μ` at every map to a perfect field: it is then contained in the standard lattice. -/
theorem mem_schubertWittLatticeSubfunctor_iff_forall_perfectField [PerfectRing A.obj p]
    {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  and_iff_right_of_imp fun h ↦
    le_iff_forall_perfectField.mpr fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_standard]
      exact (h φ).le_standard

/-- **`Gr_{≤μ}` is closed among the lattices contained in the standard lattice.** For a lattice
`Λ ⊆ W(A)ⁿ` there is an ideal `I` of `A` such that a map `f : A → A'` of coefficient rings carries
`Λ` into `Gr_{≤μ}` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff_of_le_standard
    (μ : Fin n → ℕ) {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ A'),
      (wittLatticeFunctor p n).map f Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A' ↔
        I ≤ RingHom.ker f.hom.hom := by
  -- Choose `m` with `p ^ m W(A)ⁿ ⊆ Λ`.
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A.obj))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  obtain ⟨I, hI⟩ : ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p]
      (ψ : A.obj →+* K), (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ ↔
        I ≤ RingHom.ker ψ :=
    ⟨_, fun K _ _ _ ψ ↦ hasQuotientTypeLE_awayNatCastBaseChange_iff hΛ
      ((diagonal_const_natCast_le_iff m _).mpr hm) ψ⟩
  refine ⟨I, fun {A'} f ↦ ⟨fun h a ha ↦ ?_, fun h ↦ ⟨?_, fun K _ _ _ φ ↦ ?_⟩⟩⟩
  · have hA' := isReducedFpAlgebra_iff.mp A'.property
    have := hA'.1
    refine eq_zero_of_forall_map_perfectField_eq_zero p hA'.2 fun K _ _ _ φ ↦ ?_
    have h' := h.2 φ
    rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp,
      hI] at h'
    exact h' ha
  · rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_standard (WittVector.map f.hom.hom)]
    exact awayNatCastBaseChange_mono _ hΛ
  · rw [wittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp, hI]
    exact fun a ha ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h ha), map_zero]

omit [Fact p.Prime] in
/-- The quotient of a coefficient ring by a radical ideal is a coefficient ring. -/
private theorem isReducedFpAlgebra_quotient {J : Ideal A.obj} (hJ : J.IsRadical) :
    isReducedFpAlgebra p (CommRingCat.of (A.obj ⧸ J)) :=
  isReducedFpAlgebra_iff.mpr ⟨(Ideal.isRadical_iff_quotient_reduced J).mp hJ, by
    rw [← map_natCast (Ideal.Quotient.mk J), (isReducedFpAlgebra_iff.mp A.property).2, map_zero]⟩

/-- The quotient of a perfect coefficient ring by a radical ideal is perfect. The zero ring, which
does not have characteristic `p`, is a separate case. -/
private theorem perfectRing_quotient [PerfectRing A.obj p] {J : Ideal A.obj} (hJ : J.IsRadical) :
    PerfectRing (A.obj ⧸ J) p := by
  rcases subsingleton_or_nontrivial A.obj with hs | hs
  · have : Subsingleton (A.obj ⧸ J) := Ideal.Quotient.mk_surjective.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
      (isReducedFpAlgebra_iff.mp A.property).2
    exact hJ.perfectRing_quotient p

/-- The closedness of `Gr_{≤μ}` over a perfect ring `A`. The general case
`TauCeti.AffineGrassmannian.exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff` reduces to the
perfection of `A`. -/
private theorem exists_ideal_map_mem_iff_of_perfectRing [PerfectRing A.obj p]
    (μ : Fin n → ℕ) (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A'.obj p]
      (f : A ⟶ A'), (wittLatticeFunctor p n).map f Λ ∈
        (schubertWittLatticeSubfunctor p n μ).obj A' ↔ I ≤ RingHom.ker f.hom.hom := by
  -- The locus where `Λ` lies in the standard lattice is the spectrum of a perfect ring `A ⧸ J`.
  set I₀ := wittIncidenceIdeal Λ (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))
  set J := I₀.radical
  have hJ : J.IsRadical := I₀.radical_isRadical
  let A₁ : (isReducedFpAlgebra.{u} p).FullSubcategory :=
    ⟨CommRingCat.of (A.obj ⧸ J), isReducedFpAlgebra_quotient hJ⟩
  have : PerfectRing A₁.obj p := perfectRing_quotient hJ
  let π : A ⟶ A₁ := ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hinc {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A'.obj p] (f : A ⟶ A') :
      I₀ ≤ RingHom.ker f.hom.hom ↔ (wittLatticeFunctor p n).map f Λ ≤
        standard (𝕎 A'.obj) (Localization.Away (p : 𝕎 A'.obj)) (Fin n) := by
    rw [wittIncidenceIdeal_le_ker_iff (isReducedFpAlgebra_iff.mp A'.property).2,
      awayNatCastBaseChange_standard, wittLatticeFunctor_map_apply]
  obtain ⟨I₁, hI₁⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff_of_le_standard μ
    ((hinc π).mp (Ideal.le_radical.trans Ideal.mk_ker.ge))
  refine ⟨I₁.comap (Ideal.Quotient.mk J), fun {A'} _ f ↦ ?_⟩
  -- For a map `f` killing `J`, that is, factoring through `A ⧸ J`, this is the criterion there.
  have key (h : J ≤ RingHom.ker f.hom.hom) : (wittLatticeFunctor p n).map f Λ ∈
      (schubertWittLatticeSubfunctor p n μ).obj A' ↔
        I₁.comap (Ideal.Quotient.mk J) ≤ RingHom.ker f.hom.hom := by
    let g : A₁ ⟶ A' := ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.lift J f.hom.hom h))
    have hg : π ≫ g = f := by
      ext x
      rfl
    have hker : RingHom.ker f.hom.hom = (RingHom.ker g.hom.hom).comap (Ideal.Quotient.mk J) := by
      ext x
      rfl
    rw [hker, Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective, ← hI₁ g, ← hg,
      Functor.map_comp, ConcreteCategory.comp_apply]
  refine ⟨fun h ↦ (key fun x hx ↦ ?_).mp h, fun h ↦ (key ?_).mpr h⟩
  · -- The kernel of `f` contains `I₀` and is radical since `A'` is reduced.
    have := (isReducedFpAlgebra_iff.mp A'.property).1
    obtain ⟨k, hk⟩ := hx
    exact IsNilpotent.eq_zero ⟨k, (map_pow f.hom.hom x k).symm.trans ((hinc f).mpr h.1 hk)⟩
  · exact (Ideal.mk_ker (I := J)).ge.trans ((Ideal.comap_mono bot_le).trans h)

/-- **The bounded piece `Gr_{≤μ}` is closed.** For a Witt vector lattice `Λ` over a coefficient ring
`A` there is an ideal `I` of `A` such that a map `f : A → A'` to a perfect ring carries `Λ` into
`Gr_{≤μ}` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff
    (μ : Fin n → ℕ) (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ {A' : (isReducedFpAlgebra.{u} p).FullSubcategory} [PerfectRing A'.obj p]
      (f : A ⟶ A'), (wittLatticeFunctor p n).map f Λ ∈
        (schubertWittLatticeSubfunctor p n μ).obj A' ↔ I ≤ RingHom.ker f.hom.hom := by
  rcases subsingleton_or_nontrivial A.obj with hs | hs
  · have : PerfectRing A.obj p :=
      ⟨Function.injective_of_subsingleton _, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    exact exists_ideal_map_mem_iff_of_perfectRing μ Λ
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (isReducedFpAlgebra_iff.mp A.property).2
  -- Take the ideal of the base change of `Λ` to the perfection `P` of `A`, and contract it to `A`.
  let P : (isReducedFpAlgebra.{u} p).FullSubcategory :=
    ⟨CommRingCat.of (PerfectClosure A.obj p), isReducedFpAlgebra_iff.mpr
      ⟨inferInstanceAs (IsReduced (PerfectClosure A.obj p)),
        CharP.cast_eq_zero (PerfectClosure A.obj p) p⟩⟩
  have : PerfectRing P.obj p := inferInstanceAs (PerfectRing (PerfectClosure A.obj p) p)
  let π : A ⟶ P := ObjectProperty.homMk (CommRingCat.ofHom (PerfectClosure.of A.obj p))
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_iff_of_perfectRing μ ((wittLatticeFunctor p n).map π Λ)
  refine ⟨I.comap (PerfectClosure.of A.obj p), fun {A'} _ f ↦ ?_⟩
  rcases subsingleton_or_nontrivial A'.obj with hs' | hs'
  · -- Over the zero ring both conditions hold.
    obtain ⟨I', hI'⟩ := exists_ideal_map_mem_iff_of_perfectRing μ ((wittLatticeFunctor p n).map f Λ)
    refine iff_of_true ?_ fun x _ ↦ Subsingleton.elim _ _
    simpa using (hI' (𝟙 A')).mpr fun x _ ↦ Subsingleton.elim _ _
  have hA' := isReducedFpAlgebra_iff.mp A'.property
  have := hA'.1
  have : CharP A'.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA'.2
  -- The map `f` extends to `P`, and elements of `P` have `p`-power powers in `A`.
  let g : P ⟶ A' := ObjectProperty.homMk (CommRingCat.ofHom
    (PerfectRing.lift (PerfectClosure.of A.obj p) f.hom.hom p))
  have hgx (x : A.obj) : g.hom.hom (PerfectClosure.of A.obj p x) = f.hom.hom x :=
    PerfectRing.lift_comp_apply _ _ p x
  have hg : π ≫ g = f := by
    ext x
    exact hgx x
  rw [← hg, Functor.map_comp, ConcreteCategory.comp_apply, hI g, hg]
  refine ⟨fun h x hx ↦ (hgx x).symm.trans (h hx), fun h x hx ↦ ?_⟩
  obtain ⟨k, a, ha⟩ := IsPRadical.pow_mem (PerfectClosure.of A.obj p) p x
  have ha' : f.hom.hom a = 0 := h (Ideal.mem_comap.mpr (ha ▸ I.pow_mem_of_mem hx _
    (pow_pos (Nat.Prime.pos Fact.out) k)))
  refine IsNilpotent.eq_zero ⟨p ^ k, ?_⟩
  rw [← hgx, ha] at ha'
  exact (map_pow g.hom.hom x _).symm.trans ha'

/-- **Lattices with a Demazure filtration lie in `Gr_{≤μ}`.** If `Λ ⊆ W(A)ⁿ` is a lattice and
`W(A)ⁿ ⧸ Λ` carries a Demazure filtration of type `μ` for the ideal `(p)`, then `Λ` lies in
`Gr_{≤μ}`. -/
theorem mem_schubertWittLatticeSubfunctor_of_demazureFiltration {Λ : (wittLatticeFunctor p n).obj A}
    (hΛ : Λ ≤ standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n))
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ)) :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj A := by
  exact ⟨hΛ, fun K _ _ _ φ ↦
    hasQuotientTypeLE_awayNatCastBaseChange_of_demazureFiltration hΛ F φ⟩

/-- **The points of `Gr_{≤μ}` over a perfect field** `k` are the lattices `Λ ⊆ W(k)ⁿ` whose quotient
has type at most `μ`. -/
theorem mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE {k : Type u} [Field k] [CharP k p]
    [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      ProjectiveLattice.HasQuotientTypeLE (R := 𝕎 k) μ Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hid : Λ.awayNatCastBaseChange (WittVector.map (RingHom.id k)) = Λ := by
      rw [WittVector.map_id]
      exact awayNatCastBaseChange_id Λ
    exact hid ▸ h.2 (RingHom.id k)
  · obtain ⟨hΛ, ⟨F⟩⟩ := hasQuotientTypeLE_iff_nonempty_demazureFiltration.mp h
    rw [(WittVector.irreducible p).maximalIdeal_eq] at F
    exact mem_schubertWittLatticeSubfunctor_of_demazureFiltration hΛ F

/-- **Demazure filtrations and `Gr_{≤μ}` over a perfect field.** Over a perfect field `k`, the
points of `Gr_{≤μ}` are the lattices `Λ ⊆ W(k)ⁿ` for which `W(k)ⁿ ⧸ Λ` carries a Demazure filtration
of type `μ`. -/
theorem mem_schubertWittLatticeSubfunctor_iff_nonempty_demazureFiltration {k : Type u} [Field k]
    [CharP k p] [PerfectRing k p] (hk : isReducedFpAlgebra p (CommRingCat.of k))
    {Λ : (wittLatticeFunctor p n).obj ⟨CommRingCat.of k, hk⟩} :
    Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      Λ ≤ standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin n) ∧
        Nonempty ((Ideal.span {(p : 𝕎 k)}).DemazureFiltration μ
          (RelQuotient (standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin n)) Λ)) := by
  rw [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE,
    hasQuotientTypeLE_iff_nonempty_demazureFiltration, (WittVector.irreducible p).maximalIdeal_eq]

/-- **Monotonicity in the bound.** If `μ` and `μ'` have the same total and `∑ i, min k (μ' i) ≤ ∑ i,
min k (μ i)` for all `k`, that is, if `μ'` dominates `μ`, then `Gr_{≤μ}` is contained in `Gr_{≤μ'}`.
-/
theorem schubertWittLatticeSubfunctor_mono {μ' : Fin n → ℕ} (hsum : ∑ i, μ i = ∑ i, μ' i)
    (hmin : ∀ k, ∑ i, min k (μ' i) ≤ ∑ i, min k (μ i)) :
    schubertWittLatticeSubfunctor.{u} p n μ ≤ schubertWittLatticeSubfunctor p n μ' :=
  fun _ _ hΛ ↦ ⟨hΛ.1, fun _ _ _ _ φ ↦ (hΛ.2 φ).mono hsum hmin⟩

/-- The standard lattice is the only point of `Gr_{≤0}`. -/
@[simp]
theorem mem_schubertWittLatticeSubfunctor_zero_iff {Λ : (wittLatticeFunctor p n).obj A} :
    Λ ∈ (schubertWittLatticeSubfunctor p n 0).obj A ↔
      Λ = standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n) := by
  refine ⟨fun h ↦ eq_of_le_of_forall_perfectField h.1 fun K _ _ _ φ ↦ ?_, ?_⟩
  · rw [awayNatCastBaseChange_standard, hasQuotientTypeLE_zero_iff.mp (h.2 φ)]
  · rintro rfl
    exact ⟨le_rfl, fun K _ _ _ φ ↦ by
      rw [awayNatCastBaseChange_standard, hasQuotientTypeLE_zero_iff]⟩

/-- The lattice `diag(p^μ) W(A)ⁿ` lies in `Gr_{≤μ}`. -/
theorem diagonal_mem_schubertWittLatticeSubfunctor (μ : Fin n → ℕ)
    (A : (isReducedFpAlgebra.{u} p).FullSubcategory) :
    diagonal (fun i ↦ (μ i : ℤ)) (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) ∈
      (schubertWittLatticeSubfunctor p n μ).obj A := by
  refine ⟨diagonal_natCast_le_standard μ _, fun K _ _ _ φ ↦ ?_⟩
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]
  exact hasQuotientTypeLE_diagonal (WittVector.irreducible p) _ μ

/-- **The bounded pieces have bounded poles.** Over a perfect ring `A`, if no part of `μ` exceeds
`m`, then every lattice `Λ` in `Gr_{≤μ}` satisfies `p ^ m W(A)ⁿ ⊆ Λ ⊆ W(A)ⁿ`, so it is bounded by `p
^ m`. -/
theorem schubertWittLatticeSubfunctor_obj_subset_bounded [PerfectRing A.obj p] {m : ℕ}
    (hm : ∀ i, μ i ≤ m) :
    (schubertWittLatticeSubfunctor p n μ).obj A ⊆ (boundedWittLatticeSubfunctor p n m).obj A := by
  intro Λ hΛ
  refine mem_boundedWittLatticeSubfunctor.mpr (isBoundedBy_iff.mpr
    ⟨(diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))).mp ?_,
      fun v hv ↦ SMulMemClass.smul_mem _ (hΛ.1 hv)⟩)
  refine le_iff_forall_perfectField.mpr
    fun K _ _ _ φ ↦ ?_
  rw [awayNatCastBaseChange_diagonal _ _ _ (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)),
    diagonal_const_natCast_le_iff]
  refine (isBoundedBy_iff.mp ((hΛ.2 φ).isBoundedBy hm (Ideal.pow_mem_pow ?_ m))).1
  exact (mem_maximalIdeal _).mpr (WittVector.irreducible p).not_isUnit

end TauCeti.AffineGrassmannian
